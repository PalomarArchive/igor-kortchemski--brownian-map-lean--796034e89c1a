/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Moments of the increments of a uniform excursion

The number of nonnegative unit-step paths between two levels, the Doob transform of the
corresponding walk killed at `-1`, uniform polynomial moment bounds for its increments, and
the resulting moment bound for the increments of a uniform nonnegative excursion of fixed
even order.
-/

@[expose] public section

open Finset

namespace BrownianMap

/-- The number of paths of length `k` from `a` to `b` with steps `1` and `-1` that stay
nonnegative. -/
def pathCount : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a = b then 1 else 0
  | k + 1, 0, b => pathCount k 1 b
  | k + 1, a + 1, b => pathCount k (a + 2) b + pathCount k a b

/-- A walk of length `k` starting at `a` cannot reach a level above `a + k`. -/
theorem pathCount_eq_zero_of_lt {k a b : ℕ} (h : a + k < b) : pathCount k a b = 0 := by
  induction k generalizing a with
  | zero =>
      simp only [pathCount]
      split_ifs with hab
      · omega
      · rfl
  | succ k ih =>
      cases a with
      | zero =>
          rw [pathCount]
          exact ih (a := 1) (by omega)
      | succ a =>
          rw [pathCount]
          rw [ih (a := a + 2) (by omega), ih (a := a) (by omega), add_zero]

private theorem pathCount_eq_zero_of_odd {k a b : ℕ} (h : Odd (k + a + b)) :
    pathCount k a b = 0 := by
  induction k generalizing a b with
  | zero =>
      simp only [pathCount]
      split_ifs with hab
      · subst hab
        obtain ⟨t, ht⟩ := h
        omega
      · rfl
  | succ k ih =>
      cases a with
      | zero =>
          rw [pathCount]
          apply ih
          rw [show k + 1 + b = (k + 1) + 0 + b by omega] at h
          exact h
      | succ a =>
          rw [pathCount]
          have h2 : Odd (k + (a + 2) + b) := by
            rw [show k + (a + 2) + b = (k + 1) + (a + 1) + b by omega]
            exact h
          have h0 : Odd (k + a + b) := by
            obtain ⟨t, ht⟩ := h
            refine ⟨t - 1, ?_⟩
            omega
          rw [ih (a := a + 2) h2, ih (a := a) h0, add_zero]

private theorem pathCount_succ_right (k a b : ℕ) :
    pathCount (k + 1) a b =
      pathCount k a (b + 1) + (if b = 0 then 0 else pathCount k a (b - 1)) := by
  induction k generalizing a b with
  | zero =>
      cases a <;> cases b <;> simp [pathCount, eq_comm]
      all_goals try omega
  | succ k ih =>
      cases a with
      | zero =>
          rw [pathCount]
          rw [ih 1 b]
          cases b with
          | zero => simp [pathCount]
          | succ b => simp [pathCount]
      | succ a =>
          rw [pathCount]
          rw [ih (a + 2) b, ih a b]
          cases b with
          | zero => simp [pathCount]
          | succ b =>
              have h1 : pathCount (k + 1) (a + 1) (b + 1 + 1) =
                  pathCount k (a + 2) (b + 1 + 1) + pathCount k a (b + 1 + 1) := by rw [pathCount]
              have h2 : pathCount (k + 1) (a + 1) b =
                  pathCount k (a + 2) b + pathCount k a b := by rw [pathCount]
              simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one] at *
              rw [h1, h2]
              ring

/-- The number of nonnegative paths is symmetric under reversing the direction. -/
theorem pathCount_comm (k a b : ℕ) : pathCount k a b = pathCount k b a := by
  induction k generalizing a b with
  | zero =>
      simp only [pathCount]
      split_ifs <;> simp_all
  | succ k ih =>
      cases a with
      | zero =>
          rw [pathCount, pathCount_succ_right]
          simp only [zero_add, ite_true, add_zero]
          rw [ih b 1]
      | succ a =>
          rw [pathCount, pathCount_succ_right]
          simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
          rw [ih (a + 2) b, ih a b]

private lemma sum_range_succ_succ_eq_of_zero {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ)
    (h0 : f n = 0) (h1 : f (n + 1) = 0) :
    ∑ c ∈ range (n + 2), f c = ∑ c ∈ range n, f c := by
  rw [sum_range_succ, h1, add_zero, sum_range_succ, h0, add_zero]

/-- Splitting a nonnegative path at an intermediate time gives a convolution identity. -/
theorem pathCount_add (p q a b : ℕ) :
    pathCount (p + q) a b = ∑ c ∈ range (a + p + 1), pathCount p a c * pathCount q c b := by
  induction p generalizing a with
  | zero =>
      rw [zero_add]
      symm
      rw [Finset.sum_eq_single a]
      · simp [pathCount]
      · intro c _ hca
        simp [pathCount, Ne.symm hca]
      · intro ha
        simp at ha
  | succ p ih =>
      cases a with
      | zero =>
          rw [show p + 1 + q = (p + q) + 1 by omega, pathCount]
          rw [ih (a := 1)]
          rw [show 0 + (p + 1) + 1 = 1 + p + 1 by omega]
          apply Finset.sum_congr rfl
          intro c _
          rw [pathCount]
      | succ a =>
          rw [show p + 1 + q = (p + q) + 1 by omega, pathCount]
          rw [ih (a := a + 2), ih (a := a)]
          rw [show a + 1 + (p + 1) + 1 = a + 2 + p + 1 by omega]
          have hC : (∑ c ∈ range (a + 2 + p + 1),
                pathCount (p + 1) (a + 1) c * pathCount q c b) =
              ∑ c ∈ range (a + 2 + p + 1),
                (pathCount p (a + 2) c + pathCount p a c) * pathCount q c b := by
            apply Finset.sum_congr rfl
            intro c _
            have hsucc : pathCount (p + 1) (a + 1) c =
                pathCount p (a + 2) c + pathCount p a c := by
              change pathCount (Nat.succ p) (Nat.succ a) c = _
              rw [pathCount]
            rw [hsucc]
          rw [hC]
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          symm
          rw [show a + 2 + p + 1 = (a + p + 1) + 2 by omega]
          apply sum_range_succ_succ_eq_of_zero
          · simp [pathCount_eq_zero_of_lt (k := p) (a := a) (b := a + p + 1) (by omega)]
          · simp [pathCount_eq_zero_of_lt (k := p) (a := a) (b := a + p + 2) (by omega)]

private theorem pathCount_zero_self (k : ℕ) : pathCount k 0 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pathCount_succ_right]
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      rw [pathCount_eq_zero_of_lt (k := k) (a := 0) (b := k + 2) (by omega), zero_add, ih]

private theorem pathCount_self_zero (k : ℕ) : pathCount k k 0 = 1 := by
  rw [pathCount_comm]
  exact pathCount_zero_self k

private lemma choose_step_identity (s : ℕ) :
    (2 * s + 3) * Nat.choose (2 * s + 2) s =
      (s + 1) * Nat.choose (2 * s + 3) (s + 1) := by
  have hratio := Nat.choose_succ_right_eq (2 * s + 2) s
  rw [show 2 * s + 2 - s = s + 2 by omega] at hratio
  have hpascal := Nat.choose_succ_succ' (2 * s + 2) s
  have hC : Nat.choose (2 * s + 3) (s + 1) =
      Nat.choose (2 * s + 2) s + Nat.choose (2 * s + 2) (s + 1) := by
    simpa [Nat.add_assoc] using hpascal
  rw [hC, Nat.mul_add]
  nlinarith

private lemma choose_step_identity_general (b s : ℕ) :
    (b + 2 * s + 4) *
      ((b + 3) * Nat.choose (b + 2 * s + 3) s +
        (b + 1) * Nat.choose (b + 2 * s + 3) (s + 1)) =
      (b + 2 * s + 3) * (b + 2) * Nat.choose (b + 2 * s + 4) (s + 1) := by
  have hratio := Nat.choose_succ_right_eq (b + 2 * s + 3) s
  rw [show b + 2 * s + 3 - s = b + s + 3 by omega] at hratio
  have hpascal := Nat.choose_succ_succ' (b + 2 * s + 3) s
  have hC : Nat.choose (b + 2 * s + 4) (s + 1) =
      Nat.choose (b + 2 * s + 3) s + Nat.choose (b + 2 * s + 3) (s + 1) := by
    simpa [Nat.add_assoc] using hpascal
  rw [hC]
  nlinarith

private lemma pathCount_ballot_aux (s : ℕ) :
    ∀ b : ℕ, (b + 2 * s + 1) * pathCount (b + 2 * s) b 0 =
      (b + 1) * Nat.choose (b + 2 * s + 1) s := by
  induction s with
  | zero =>
      intro b
      simpa using congrArg (fun x => (b + 1) * x) (pathCount_self_zero b)
  | succ s ih =>
      intro b
      induction b with
      | zero =>
          have hprev := ih 1
          have hN : pathCount (0 + 2 * (s + 1)) 0 0 =
              pathCount (1 + 2 * s) 1 0 := by
            rw [show 0 + 2 * (s + 1) = (1 + 2 * s) + 1 by omega]
            change pathCount (Nat.succ (1 + 2 * s)) 0 0 = _
            rw [pathCount]
          rw [hN]
          simp only [zero_add, one_mul] at hprev ⊢
          have hn : (s + 1) * pathCount (1 + 2 * s) 1 0 =
              Nat.choose (2 * s + 2) s := by
            apply Nat.mul_left_cancel (n := 2) (by omega)
            calc
              2 * ((s + 1) * pathCount (1 + 2 * s) 1 0) =
                  (2 * s + 2) * pathCount (1 + 2 * s) 1 0 := by ring
              _ = 2 * Nat.choose (2 * s + 2) s := by
                  rw [show 2 * s + 2 = 1 + 2 * s + 1 by omega]
                  exact hprev
              _ = 2 * Nat.choose (2 * s + 2) s := rfl
          have hbin := choose_step_identity s
          apply Nat.mul_right_cancel (m := s + 1) (by omega)
          calc
            ((2 * s + 3) * pathCount (1 + 2 * s) 1 0) * (s + 1) =
                (2 * s + 3) * ((s + 1) * pathCount (1 + 2 * s) 1 0) := by ring
            _ = (2 * s + 3) * Nat.choose (2 * s + 2) s := by rw [hn]
            _ = (s + 1) * Nat.choose (2 * s + 3) (s + 1) := hbin
            _ = Nat.choose (2 * s + 3) (s + 1) * (s + 1) := by ring
      | succ b ihb =>
          -- P(b+1,s+1) uses ih (b+2) (prev s) and ihb (P(b,s+1))
          have hprev2 := ih (b + 2)
          have hrec : pathCount (b + 1 + 2 * (s + 1)) (b + 1) 0 =
              pathCount (b + 2 + 2 * s) (b + 2) 0 +
                pathCount (b + 2 * (s + 1)) b 0 := by
            have hk : b + 1 + 2 * (s + 1) = (b + 2 * (s + 1)) + 1 := by omega
            rw [hk]
            change pathCount (Nat.succ (b + 2 * (s + 1))) (Nat.succ b) 0 = _
            rw [pathCount]
            congr 2; omega
          rw [hrec]
          rw [show b + 1 + 2 * (s + 1) + 1 = b + 2 * s + 4 by omega]
          have h1 := ih (b + 2)
          have h2 := ihb
          have h1' : (b + 2 * s + 3) *
                pathCount (b + 2 + 2 * s) (b + 2) 0 =
              (b + 3) * Nat.choose (b + 2 * s + 3) s := by
            simpa [show b + 2 + 2 * s + 1 = b + 2 * s + 3 by omega,
              show b + 2 + 2 * s = b + 2 * s + 2 by omega] using h1
          have h2' : (b + 2 * s + 3) *
                pathCount (b + 2 * (s + 1)) b 0 =
              (b + 1) * Nat.choose (b + 2 * s + 3) (s + 1) := by
            simpa [show b + 2 * (s + 1) + 1 = b + 2 * s + 3 by omega,
              show b + 2 * (s + 1) = b + 2 * s + 2 by omega] using h2
          apply Nat.mul_left_cancel (n := b + 2 * s + 3) (by omega)
          calc
            (b + 2 * s + 3) * ((b + 2 * s + 4) *
                (pathCount (b + 2 + 2 * s) (b + 2) 0 +
                  pathCount (b + 2 * (s + 1)) b 0)) =
                (b + 2 * s + 4) * ((b + 2 * s + 3) *
                    pathCount (b + 2 + 2 * s) (b + 2) 0 +
                  (b + 2 * s + 3) *
                    pathCount (b + 2 * (s + 1)) b 0) := by ring
            _ = (b + 2 * s + 4) *
                ((b + 3) * Nat.choose (b + 2 * s + 3) s +
                  (b + 1) * Nat.choose (b + 2 * s + 3) (s + 1)) := by
                  rw [h1', h2']
            _ = (b + 2 * s + 3) * (b + 2) *
                  Nat.choose (b + 2 * s + 4) (s + 1) :=
                  choose_step_identity_general b s
            _ = (b + 2 * s + 3) *
                  ((b + 2) * Nat.choose (b + 2 * s + 4) (s + 1)) := by ring

private theorem pathCount_ballot_zero {k b : ℕ} (hb : b ≤ k) (he : Even (k + b)) :
    (k + 1) * pathCount k b 0 = (b + 1) * Nat.choose (k + 1) ((k - b) / 2) := by
  have hk : b + 2 * ((k - b) / 2) = k := by
    obtain ⟨t, ht⟩ := he
    omega
  rw [← hk]
  have hs : (b + 2 * ((k - b) / 2) - b) / 2 = (k - b) / 2 := by omega
  rw [hs]
  exact pathCount_ballot_aux ((k - b) / 2) b

private theorem pathCount_ballot_mul (k b : ℕ) :
    (k + 1) * pathCount k b 0 =
      if b ≤ k ∧ Even (k + b) then
        (b + 1) * Nat.choose (k + 1) ((k - b) / 2)
      else 0 := by
  by_cases h : b ≤ k ∧ Even (k + b)
  · rw [ite_eq_left h]
    exact pathCount_ballot_zero h.1 h.2
  · rw [ite_eq_right h]
    have hN : pathCount k b 0 = 0 := by
      by_cases hbk : b ≤ k
      · have hodd : Odd (k + b) := (Nat.not_even_iff_odd.mp (fun he => h ⟨hbk, he⟩))
        exact pathCount_eq_zero_of_odd (by simpa using hodd)
      · rw [pathCount_comm]
        exact pathCount_eq_zero_of_lt (by omega)
    rw [hN, mul_zero]

/-- The number of nonnegative excursions of length `2 n` from `0` is the `n`-th Catalan number. -/
theorem pathCount_two_mul_zero_zero (n : ℕ) : pathCount (2 * n) 0 0 = catalan n := by
  have hballot : (2 * n + 1) * pathCount (2 * n) 0 0 = Nat.choose (2 * n + 1) n := by
    have h := pathCount_ballot_mul (2 * n) 0
    have he : Even (2 * n + 0) := ⟨n, by omega⟩
    rw [ite_eq_left (show 0 ≤ 2 * n ∧ Even (2 * n + 0) from ⟨by omega, he⟩)] at h
    simpa using h
  have hcat : (2 * n + 1) * catalan n = Nat.choose (2 * n + 1) n := by
    have hmul : (n + 1) * ((2 * n + 1) * catalan n) =
        (n + 1) * Nat.choose (2 * n + 1) n := by
      calc
        (n + 1) * ((2 * n + 1) * catalan n) =
            (2 * n + 1) * ((n + 1) * catalan n) := by ring
        _ = (2 * n + 1) * Nat.centralBinom n := by
              rw [succ_mul_catalan_eq_centralBinom]
        _ = Nat.centralBinom n * (2 * n + 1) := by ring
        _ = Nat.choose (2 * n + 1) n * (n + 1) := by
              simpa [Nat.centralBinom, show 2 * n + 1 - n = n + 1 by omega] using
                Nat.choose_mul_succ_eq (2 * n) n
        _ = (n + 1) * Nat.choose (2 * n + 1) n := by ring
    exact Nat.mul_left_cancel (n := n + 1) (by omega) hmul
  apply Nat.mul_left_cancel (n := 2 * n + 1) (by omega)
  calc
    (2 * n + 1) * pathCount (2 * n) 0 0 = Nat.choose (2 * n + 1) n := hballot
    _ = (2 * n + 1) * catalan n := hcat.symm

private noncomputable def v (k : ℕ) : ℝ :=
  (Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k

private lemma v_nonneg (k : ℕ) : 0 ≤ v k := by
  unfold v
  positivity

private lemma v_zero : v 0 = 1 := by
  simp [v, Nat.centralBinom]

private lemma v_one : v 1 = (1 : ℝ) / 2 := by
  norm_num [v, Nat.centralBinom]

private lemma v_succ (k : ℕ) :
    v (k + 1) = ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * v k := by
  unfold v
  have hnat := Nat.succ_mul_centralBinom_succ k
  have hR : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast hnat
  rw [pow_succ]
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  have h2 : (2 : ℝ) * (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h4, h2]
  nlinarith

private lemma v_sq_upper (k : ℕ) (hk : 1 ≤ k) : (v k) ^ 2 * (2 * (k : ℝ) + 1) ≤ 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => norm_num [v_one]
      | succ k =>
          have hprev := ih (by omega)
          have hsucc := v_succ (k + 1)
          norm_num at hsucc
          have hpos : 0 ≤ v (k + 1) := v_nonneg (k + 1)
          rw [hsucc]
          push_cast at hprev ⊢
          have hden : (0 : ℝ) < 2 * ((k : ℝ) + 1) + 2 := by positivity
          field_simp [hden.ne']
          nlinarith [hprev, sq_nonneg (v (k + 1)), hpos, hden]

private lemma v_sq_lower (k : ℕ) (hk : 1 ≤ k) : 1 ≤ 4 * (k : ℝ) * (v k) ^ 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => norm_num [v_one]
      | succ k =>
          have hprev := ih (by omega)
          have hsucc := v_succ (k + 1)
          norm_num at hsucc
          have hpos : 0 ≤ v (k + 1) := v_nonneg (k + 1)
          rw [hsucc]
          push_cast at hprev ⊢
          have hden : (0 : ℝ) < 2 * ((k : ℝ) + 1) + 2 := by positivity
          field_simp [hden.ne']
          nlinarith [hprev, sq_nonneg (v (k + 1)), hpos, hden]

private noncomputable def u (k : ℕ) : ℝ :=
  (Nat.choose k (k / 2) : ℝ) / (2 : ℝ) ^ k

private lemma u_nonneg (k : ℕ) : 0 ≤ u k := by
  unfold u
  positivity

private lemma u_two_mul (k : ℕ) : u (2 * k) = v k := by
  unfold u v
  rw [show 2 * k / 2 = k by omega, Nat.centralBinom]
  have hpow : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
    rw [pow_mul]
    norm_num
  rw [hpow]

private lemma u_odd_eq (r : ℕ) : u (2 * r + 1) = v (r + 1) := by
  unfold u v
  rw [show (2 * r + 1) / 2 = r by omega, Nat.centralBinom]
  have hchoose : Nat.choose (2 * (r + 1)) (r + 1) = 2 * Nat.choose (2 * r + 1) r := by
    have hp := Nat.choose_succ_succ' (2 * r + 1) r
    rw [Nat.choose_symm_half r] at hp
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
    rw [hp]
    ring
  have hchooseR : (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) =
      2 * (Nat.choose (2 * r + 1) r : ℝ) := by exact_mod_cast hchoose
  rw [hchooseR]
  have hpow4 : (4 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ (2 * r + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
      show 2 * (r + 1) = 2 * r + 1 + 1 by omega, pow_succ]
    ring
  rw [hpow4]
  field_simp

private lemma u_sq_mul_le_one (k : ℕ) : (u k) ^ 2 * ((k : ℝ) + 1) ≤ 1 := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨r, hr⟩ := he
    have hk : k = 2 * r := by omega
    subst hk
    rw [u_two_mul]
    push_cast
    cases r with
    | zero => norm_num [v_zero]
    | succ r =>
        have h := v_sq_upper (r + 1) (by omega)
        push_cast at h ⊢
        nlinarith [sq_nonneg (v (r + 1)), h]
  · obtain ⟨r, hr⟩ := ho
    have hk : k = 2 * r + 1 := by omega
    subst hk
    rw [u_odd_eq]
    push_cast
    have h := v_sq_upper (r + 1) (by omega)
    have hpos : 0 ≤ v (r + 1) := v_nonneg (r + 1)
    push_cast at h ⊢
    nlinarith [sq_nonneg (v (r + 1)), h, hpos]

private lemma u_le_two_v {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    u m ≤ 2 * v n := by
  have hm := u_sq_mul_le_one m
  have hl := v_sq_lower n hn
  have hv2 : 0 ≤ (v n) ^ 2 := sq_nonneg (v n)
  have hnle : (n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ m + 1)
  have hmul : 4 * (n : ℝ) * (v n) ^ 2 ≤ (4 * (v n) ^ 2) * ((m : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hnle (by positivity : (0 : ℝ) ≤ 4 * (v n) ^ 2)
    nlinarith
  have hchain : (u m) ^ 2 * ((m : ℝ) + 1) ≤ (4 * (v n) ^ 2) * ((m : ℝ) + 1) := by
    calc
      (u m) ^ 2 * ((m : ℝ) + 1) ≤ 1 := hm
      _ ≤ 4 * (n : ℝ) * (v n) ^ 2 := hl
      _ ≤ (4 * (v n) ^ 2) * ((m : ℝ) + 1) := hmul
  have hsq : (u m) ^ 2 ≤ (2 * v n) ^ 2 := by
    have hpos : 0 < (m : ℝ) + 1 := by positivity
    have := le_of_mul_le_mul_right hchain hpos
    nlinarith
  have h2v : 0 ≤ 2 * v n := by linarith [v_nonneg n]
  exact (sq_le_sq₀ (u_nonneg m) h2v).mp hsq

private lemma choose_middle_eq_u (k : ℕ) :
    (Nat.choose k (k / 2) : ℝ) = u k * (2 : ℝ) ^ k := by
  unfold u
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2]

private lemma pathCount_b_zero_le_u (k b : ℕ) :
    (pathCount k b 0 : ℝ) ≤
      ((b : ℝ) + 1) * (Nat.choose (k + 1) ((k + 1) / 2) : ℝ) / ((k : ℝ) + 1) := by
  by_cases h : b ≤ k ∧ Even (k + b)
  · have hb := pathCount_ballot_mul k b
    rw [ite_eq_left h] at hb
    have hbR : ((k : ℝ) + 1) * (pathCount k b 0 : ℝ) =
        ((b : ℝ) + 1) * (Nat.choose (k + 1) ((k - b) / 2) : ℝ) := by
      exact_mod_cast hb
    have hchoose := Nat.choose_le_middle ((k - b) / 2) (k + 1)
    have hchooseR : (Nat.choose (k + 1) ((k - b) / 2) : ℝ) ≤
        (Nat.choose (k + 1) ((k + 1) / 2) : ℝ) := by exact_mod_cast hchoose
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc
      (pathCount k b 0 : ℝ) =
          (((b : ℝ) + 1) * (Nat.choose (k + 1) ((k - b) / 2) : ℝ)) /
            ((k : ℝ) + 1) := by
            rw [eq_div_iff hkpos.ne']
            linarith
      _ ≤ (((b : ℝ) + 1) * (Nat.choose (k + 1) ((k + 1) / 2) : ℝ)) /
            ((k : ℝ) + 1) := by
            gcongr
      _ = ((b : ℝ) + 1) * (Nat.choose (k + 1) ((k + 1) / 2) : ℝ) /
            ((k : ℝ) + 1) := by ring
  · have hb := pathCount_ballot_mul k b
    rw [ite_eq_right h] at hb
    have hN : pathCount k b 0 = 0 := by
      rcases Nat.mul_eq_zero.mp hb with hk | hN
      · omega
      · exact hN
    rw [hN, Nat.cast_zero]
    positivity

private lemma catalan_cast_div_four_pow (n : ℕ) :
    (catalan n : ℝ) / (4 : ℝ) ^ n = v n / ((n : ℝ) + 1) := by
  unfold v
  have h := succ_mul_catalan_eq_centralBinom n
  have hR : ((n : ℝ) + 1) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
    exact_mod_cast h
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpos, h4]
  linarith

private lemma z_div_two_pow (n : ℕ) :
    (pathCount (2 * n) 0 0 : ℝ) / (2 : ℝ) ^ (2 * n) =
      v n / ((n : ℝ) + 1) := by
  rw [show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num,
    pathCount_two_mul_zero_zero]
  exact catalan_cast_div_four_pow n

private lemma density_core {n j b : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    (pathCount (2 * n - j) b 0 : ℝ) * (2 : ℝ) ^ j ≤
      4 * ((b : ℝ) + 1) * (pathCount (2 * n) 0 0 : ℝ) := by
  set k := 2 * n - j with hk
  have hkn : n ≤ k + 1 := by omega
  have hchoose_le := pathCount_b_zero_le_u k b
  have hu := u_le_two_v (n := n) (m := k + 1) hn hkn
  have hmid := choose_middle_eq_u (k + 1)
  have h2pow : (2 : ℝ) ^ (k + 1 + j) = 2 * (2 : ℝ) ^ (2 * n) := by
    rw [show k + 1 + j = 2 * n + 1 by omega, pow_succ]
    ring
  have hkn_ge : (n : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : n + 1 ≤ k + 1)
  have hdiv : ((b : ℝ) + 1) / ((k : ℝ) + 1) ≤ ((b : ℝ) + 1) / ((n : ℝ) + 1) := by
    have hb : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact div_le_div_of_nonneg_left hb hnpos hkn_ge
  have hdenpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  calc
    (pathCount (2 * n - j) b 0 : ℝ) * (2 : ℝ) ^ j
      = (pathCount k b 0 : ℝ) * (2 : ℝ) ^ j := by rw [hk]
    _ ≤ (((b : ℝ) + 1) *
          (Nat.choose (k + 1) ((k + 1) / 2) : ℝ) / ((k : ℝ) + 1)) *
            (2 : ℝ) ^ j := by
          gcongr
    _ = (((b : ℝ) + 1) / ((k : ℝ) + 1)) * u (k + 1) *
          (2 : ℝ) ^ (k + 1 + j) := by
          rw [hmid]
          ring
    _ = (((b : ℝ) + 1) / ((k : ℝ) + 1)) * u (k + 1) *
          (2 * (2 : ℝ) ^ (2 * n)) := by rw [h2pow]
    _ ≤ (((b : ℝ) + 1) / ((k : ℝ) + 1)) * (2 * v n) *
          (2 * (2 : ℝ) ^ (2 * n)) := by
          gcongr
    _ ≤ (((b : ℝ) + 1) / ((n : ℝ) + 1)) * (2 * v n) *
          (2 * (2 : ℝ) ^ (2 * n)) := by
          gcongr
          exact mul_nonneg (by norm_num) (v_nonneg n)
    _ = 4 * ((b : ℝ) + 1) *
          ((2 : ℝ) ^ (2 * n) * (v n / ((n : ℝ) + 1))) := by
          ring
    _ = 4 * ((b : ℝ) + 1) * (pathCount (2 * n) 0 0 : ℝ) := by
          rw [← z_div_two_pow n]
          field_simp [hden2pos.ne']

private noncomputable def q (k a b : ℕ) : ℝ :=
  (pathCount k a b : ℝ) * ((2 : ℝ)⁻¹) ^ k * ((b : ℝ) + 1) / ((a : ℝ) + 1)

private noncomputable def qUp (x : ℕ) : ℝ :=
  ((x : ℝ) + 2) / (2 * ((x : ℝ) + 1))

private noncomputable def qDown (x : ℕ) : ℝ :=
  (x : ℝ) / (2 * ((x : ℝ) + 1))

private lemma q_nonneg (k a b : ℕ) : 0 ≤ q k a b := by
  unfold q
  positivity

private lemma qUp_add_qDown (x : ℕ) : qUp x + qDown x = 1 := by
  unfold qUp qDown
  have hx : ((x : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hx]
  ring

private lemma sum_q_range {k a N : ℕ} (h : a + k ≤ N) (f : ℕ → ℝ) :
    ∑ b ∈ range (N + 1), q k a b * f b =
      ∑ b ∈ range (a + k + 1), q k a b * f b := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro b hbN hbnot
  have hlt : a + k < b := by
    simp only [mem_range] at hbN hbnot
    omega
  simp [q, pathCount_eq_zero_of_lt hlt]

private lemma sum_pathCount_mul_succ (k a : ℕ) :
    ∑ b ∈ range (a + k + 1), (pathCount k a b) * (b + 1) =
      (a + 1) * 2 ^ k := by
  induction k generalizing a with
  | zero =>
      simp only [Nat.add_zero, pow_zero, mul_one]
      rw [Finset.sum_eq_single a]
      · simp [pathCount]
      · intro b _ hba
        simp [pathCount, Ne.symm hba]
      · intro ha
        simp at ha
  | succ k ih =>
      cases a with
      | zero =>
          rw [show 0 + (k + 1) + 1 = 1 + k + 1 by omega]
          rw [show 0 + 1 = 1 by rfl]
          -- term pathCount (k+1) 0 b = pathCount k 1 b
          have hterm : ∀ b ∈ range (1 + k + 1),
              pathCount (k + 1) 0 b * (b + 1) = pathCount k 1 b * (b + 1) := by
            intro b _
            have hk : k + 1 = Nat.succ k := rfl
            rw [hk, pathCount]
          rw [Finset.sum_congr rfl hterm]
          rw [ih (a := 1)]
          rw [pow_succ]
          ring
      | succ a =>
          rw [show a + 1 + (k + 1) + 1 = a + k + 3 by omega]
          have hterm : ∀ b ∈ range (a + k + 3),
              pathCount (k + 1) (a + 1) b * (b + 1) =
                (pathCount k (a + 2) b + pathCount k a b) * (b + 1) := by
            intro b _
            have hk : k + 1 = Nat.succ k := rfl
            rw [hk, pathCount]
          rw [Finset.sum_congr rfl hterm]
          simp_rw [add_mul, Finset.sum_add_distrib]
          rw [show a + k + 3 = a + 2 + k + 1 by omega]
          rw [ih (a := a + 2)]
          have hext : ∑ b ∈ range (a + 2 + k + 1), pathCount k a b * (b + 1) =
              ∑ b ∈ range (a + k + 1), pathCount k a b * (b + 1) := by
            rw [show a + 2 + k + 1 = (a + k + 1) + 2 by omega]
            apply sum_range_succ_succ_eq_of_zero
            · simp [pathCount_eq_zero_of_lt (k := k) (a := a) (b := a + k + 1) (by omega)]
            · simp [pathCount_eq_zero_of_lt (k := k) (a := a) (b := a + k + 2) (by omega)]
          rw [hext, ih (a := a)]
          rw [pow_succ]
          ring

private lemma q_sum (k a : ℕ) :
    ∑ b ∈ range (a + k + 1), q k a b = 1 := by
  have hsum := sum_pathCount_mul_succ k a
  have hsumR : ∑ b ∈ range (a + k + 1),
      (pathCount k a b : ℝ) * ((b : ℝ) + 1) = ((a : ℝ) + 1) * (2 : ℝ) ^ k := by
    exact_mod_cast hsum
  unfold q
  calc
    ∑ b ∈ range (a + k + 1),
        (pathCount k a b : ℝ) * ((2 : ℝ)⁻¹) ^ k * ((b : ℝ) + 1) / ((a : ℝ) + 1)
      = ((2 : ℝ)⁻¹) ^ k / ((a : ℝ) + 1) *
          ∑ b ∈ range (a + k + 1), (pathCount k a b : ℝ) * ((b : ℝ) + 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = 1 := by
          rw [hsumR]
          have ha : (a : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (2 : ℝ) ≠ 0 := by norm_num
          field_simp [ha, h2]
          rw [← mul_pow]
          norm_num

private lemma q_succ (k a b : ℕ) :
    q (k + 1) a b =
      qDown (b + 1) * q k a (b + 1) +
        (if b = 0 then 0 else qUp (b - 1) * q k a (b - 1)) := by
  unfold q qUp qDown
  rw [pathCount_succ_right]
  cases b with
  | zero =>
      simp only [Nat.cast_zero, zero_add, ite_true, add_zero, Nat.cast_one]
      have hpow : ((2 : ℝ)⁻¹) ^ (k + 1) = ((2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹) ^ k := by
        rw [pow_succ']
      rw [hpow]
      have ha : (a : ℝ) + 1 ≠ 0 := by positivity
      field_simp [ha]
  | succ b =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
      have hpow : ((2 : ℝ)⁻¹) ^ (k + 1) = ((2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹) ^ k := by
        rw [pow_succ']
      rw [hpow]
      have ha : (a : ℝ) + 1 ≠ 0 := by positivity
      field_simp [ha]
      ring

private noncomputable def moment (m k a : ℕ) : ℝ :=
  ∑ b ∈ range (a + k + 1), q k a b * (((b : ℝ) - (a : ℝ)) ^ (2 * m))

private lemma sum_range_two_shift (f : ℕ → ℝ) (n : ℕ) :
    ∑ x ∈ range (n + 2), f x = f 0 + f 1 + ∑ x ∈ range n, f (x + 2) := by
  rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ']
  have h : ∑ x ∈ range (n + 1), f (x + 1) = ∑ x ∈ range n, f (x + 2) + f 1 := by
    simpa using Finset.sum_range_succ' (fun x => f (x + 1)) n
  rw [h]
  ring

private lemma moment_succ (m k a : ℕ) :
    moment m (k + 1) a =
      ∑ x ∈ range (a + k + 1), q k a x *
        (qUp x * (((x : ℝ) - (a : ℝ) + 1) ^ (2 * m)) +
         qDown x * (((x : ℝ) - (a : ℝ) - 1) ^ (2 * m))) := by
  unfold moment
  rw [show a + (k + 1) + 1 = (a + k + 1) + 1 by omega]
  rw [Finset.sum_range_succ']
  simp_rw [q_succ]
  simp only [Nat.succ_ne_zero, ite_false, ite_true, Nat.succ_sub_one, Nat.cast_zero]
  let F : ℕ → ℝ := fun b => (((b : ℝ) - (a : ℝ)) ^ (2 * m))
  let H : ℕ → ℝ := fun x => qDown x * q k a x *
    (((x : ℝ) - (a : ℝ) - 1) ^ (2 * m))
  have hH0 : H 0 = 0 := by
    simp [H, qDown]
  have hH1 : H 1 = qDown (0 + 1) * q k a (0 + 1) * F 0 := by
    simp [H, F]
  have hshift : ∑ x ∈ range (a + k + 1), H x =
      ∑ x ∈ range (a + k + 3), H x := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro x hx hxnot
    have hlt : a + k < x := by
      simp only [mem_range] at hx hxnot
      omega
    simp [H, q, pathCount_eq_zero_of_lt hlt]
  have hHsum : ∑ x ∈ range (a + k + 3), H x =
      H 1 + ∑ b ∈ range (a + k + 1), H (b + 2) := by
    rw [show a + k + 3 = (a + k + 1) + 2 by omega]
    rw [sum_range_two_shift]
    rw [hH0, zero_add]
  have hFbase (x : ℕ) :
      (((x : ℝ) - (a : ℝ) + 1) ^ (2 * m)) = ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m)) := by
    congr 1
    push_cast
    ring
  have hHcalc : ∑ x ∈ range (a + k + 1), H x =
      qDown (0 + 1) * q k a (0 + 1) * (0 - (a : ℝ)) ^ (2 * m) +
        ∑ x ∈ range (a + k + 1),
          qDown (x + 1 + 1) * q k a (x + 1 + 1) * ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m)) := by
    calc
      ∑ x ∈ range (a + k + 1), H x = ∑ x ∈ range (a + k + 3), H x := hshift
      _ = H 1 + ∑ b ∈ range (a + k + 1), H (b + 2) := hHsum
      _ = qDown (0 + 1) * q k a (0 + 1) * (0 - (a : ℝ)) ^ (2 * m) +
            ∑ b ∈ range (a + k + 1), H (b + 2) := by
            rw [hH1]
            simp [F]
      _ = qDown (0 + 1) * q k a (0 + 1) * (0 - (a : ℝ)) ^ (2 * m) +
            ∑ x ∈ range (a + k + 1),
              qDown (x + 1 + 1) * q k a (x + 1 + 1) *
                ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro x _
            have hbase : (((x + 2 : ℕ) : ℝ) - (a : ℝ) - 1) =
                (((x + 1 : ℕ) : ℝ) - (a : ℝ)) := by
              push_cast
              ring
            simp only [H, hbase]
  have hRsplit : (∑ x ∈ range (a + k + 1), q k a x *
        (qUp x * (((x : ℝ) - (a : ℝ) + 1) ^ (2 * m)) +
         qDown x * (((x : ℝ) - (a : ℝ) - 1) ^ (2 * m)))) =
      (∑ x ∈ range (a + k + 1), qUp x * q k a x *
          ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m))) +
        ∑ x ∈ range (a + k + 1), H x := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro x _
      rw [hFbase x]
      ring
    · apply Finset.sum_congr rfl
      intro x _
      simp only [H]
      ring
  have hLcalc : (∑ x ∈ range (a + k + 1),
        (qDown (x + 1 + 1) * q k a (x + 1 + 1) + qUp x * q k a x) *
          ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m)) +
        (qDown (0 + 1) * q k a (0 + 1) + 0) * (0 - (a : ℝ)) ^ (2 * m)) =
      (∑ x ∈ range (a + k + 1), qUp x * q k a x *
          ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m))) +
        (qDown (0 + 1) * q k a (0 + 1) * (0 - (a : ℝ)) ^ (2 * m) +
          ∑ x ∈ range (a + k + 1),
            qDown (x + 1 + 1) * q k a (x + 1 + 1) *
              ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m))) := by
    have hsum : (∑ x ∈ range (a + k + 1),
        (qDown (x + 1 + 1) * q k a (x + 1 + 1) + qUp x * q k a x) *
          ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m))) =
        (∑ x ∈ range (a + k + 1),
          qDown (x + 1 + 1) * q k a (x + 1 + 1) *
            ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m))) +
          ∑ x ∈ range (a + k + 1), qUp x * q k a x *
            ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m)) := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
    rw [hsum]
    simp only [add_zero]
    ring
  calc
    (∑ x ∈ range (a + k + 1),
        (qDown (x + 1 + 1) * q k a (x + 1 + 1) + qUp x * q k a x) *
          ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m)) +
        (qDown (0 + 1) * q k a (0 + 1) + 0) * (0 - (a : ℝ)) ^ (2 * m))
      = (∑ x ∈ range (a + k + 1), qUp x * q k a x *
          ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m))) +
        (qDown (0 + 1) * q k a (0 + 1) * (0 - (a : ℝ)) ^ (2 * m) +
          ∑ x ∈ range (a + k + 1),
            qDown (x + 1 + 1) * q k a (x + 1 + 1) *
              ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m))) := hLcalc
    _ = (∑ x ∈ range (a + k + 1), qUp x * q k a x *
          ((((x + 1 : ℕ) : ℝ) - (a : ℝ)) ^ (2 * m))) +
        ∑ x ∈ range (a + k + 1), H x := by rw [hHcalc]
    _ = (∑ x ∈ range (a + k + 1), q k a x *
        (qUp x * (((x : ℝ) - (a : ℝ) + 1) ^ (2 * m)) +
         qDown x * (((x : ℝ) - (a : ℝ) - 1) ^ (2 * m)))) := hRsplit.symm

private noncomputable def pEven (m : ℕ) (y : ℝ) : ℝ :=
  ((y + 1) ^ (2 * m) + (y - 1) ^ (2 * m)) / 2 - y ^ (2 * m)

private noncomputable def pOdd (m : ℕ) (y : ℝ) : ℝ :=
  ((y + 1) ^ (2 * m) - (y - 1) ^ (2 * m)) / 2

private lemma pEven_one (y : ℝ) : pEven 1 y = 1 := by
  unfold pEven
  norm_num
  ring

private lemma pOdd_one (y : ℝ) : pOdd 1 y = 2 * y := by
  unfold pOdd
  norm_num
  ring

private lemma pEven_succ (m : ℕ) (y : ℝ) :
    pEven (m + 1) y =
      (y ^ 2 + 1) * pEven m y + y ^ (2 * m) + 2 * y * pOdd m y := by
  unfold pEven pOdd
  have hpow1 : (y + 1) ^ (2 * (m + 1)) = (y + 1) ^ (2 * m) * (y + 1) ^ 2 := by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
  have hpow2 : (y - 1) ^ (2 * (m + 1)) = (y - 1) ^ (2 * m) * (y - 1) ^ 2 := by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
  have hpow3 : y ^ (2 * (m + 1)) = y ^ (2 * m) * y ^ 2 := by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
  rw [hpow1, hpow2, hpow3]
  ring

private lemma pOdd_succ (m : ℕ) (y : ℝ) :
    pOdd (m + 1) y =
      (y ^ 2 + 1) * pOdd m y + 2 * y * (pEven m y + y ^ (2 * m)) := by
  unfold pEven pOdd
  have hpow1 : (y + 1) ^ (2 * (m + 1)) = (y + 1) ^ (2 * m) * (y + 1) ^ 2 := by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
  have hpow2 : (y - 1) ^ (2 * (m + 1)) = (y - 1) ^ (2 * m) * (y - 1) ^ 2 := by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
  rw [hpow1, hpow2]
  ring

private lemma pow_le_one_add_pow {u : ℝ} (hu : 0 ≤ u) {a b : ℕ} (hab : a ≤ b) :
    u ^ a ≤ 1 + u ^ b := by
  by_cases h : u ≤ 1
  · have hpa : u ^ a ≤ 1 := pow_le_one₀ hu h
    have hpb : 0 ≤ u ^ b := pow_nonneg hu b
    linarith
  · have h1 : 1 ≤ u := le_of_not_ge h
    have hpa : u ^ a ≤ u ^ b := pow_le_pow_right₀ h1 hab
    have hpb : 0 ≤ u ^ b := pow_nonneg hu b
    linarith

private lemma pEven_pOdd_abs_le (m : ℕ) (hm : 1 ≤ m) (y : ℝ) :
    |pEven m y| ≤ (10 : ℝ) ^ m * (1 + |y| ^ (2 * m - 2)) ∧
      |pOdd m y| ≤ (10 : ℝ) ^ m * |y| * (1 + |y| ^ (2 * m - 2)) := by
  induction m with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          constructor
          · rw [pEven_one]
            norm_num
          · rw [pOdd_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have habs : 0 ≤ |y| := abs_nonneg y
            norm_num
            nlinarith
      | succ n =>
          obtain ⟨ihA, ihB⟩ := ih (by omega)
          set u : ℝ := |y| with hu
          have hu0 : 0 ≤ u := by rw [hu]; positivity
          have hy2 : y ^ 2 = u ^ 2 := by
            rw [hu]
            exact (sq_abs y).symm
          have hpow_abs (k : ℕ) : |y ^ k| = u ^ k := by
            rw [abs_pow, hu]
          have hmulpow : u ^ 2 * u ^ (2 * (n + 1) - 2) = u ^ (2 * (n + 1)) := by
            rw [← pow_add]
            congr 1
            omega
          have hpow1 : u ^ (2 * (n + 1) - 2) ≤ 1 + u ^ (2 * (n + 1)) :=
            pow_le_one_add_pow hu0 (by omega)
          have hpow2 : u ^ 2 ≤ 1 + u ^ (2 * (n + 1)) :=
            pow_le_one_add_pow hu0 (by omega)
          have hCge : (1 : ℝ) ≤ (10 : ℝ) ^ (n + 1) := by
            exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)
          have hCnonneg : 0 ≤ (10 : ℝ) ^ (n + 1) := by positivity
          have hqnonneg : 0 ≤ u ^ (2 * (n + 1)) := pow_nonneg hu0 _
          have hA := ihA
          have hB := ihB
          rw [hu] at hA hB
          have hbracketA :
              (u ^ 2 + 1) * (1 + u ^ (2 * (n + 1) - 2)) +
                2 * u * (u * (1 + u ^ (2 * (n + 1) - 2))) ≤
                8 * (1 + u ^ (2 * (n + 1))) := by
            have hEq : (u ^ 2 + 1) * (1 + u ^ (2 * (n + 1) - 2)) +
                2 * u * (u * (1 + u ^ (2 * (n + 1) - 2))) =
                3 * u ^ (2 * (n + 1)) + 3 * u ^ 2 +
                  u ^ (2 * (n + 1) - 2) + 1 := by
              calc
                _ = 3 * u ^ 2 + 1 + 3 * (u ^ 2 * u ^ (2 * (n + 1) - 2)) +
                    u ^ (2 * (n + 1) - 2) := by ring
                _ = 3 * u ^ 2 + 1 + 3 * u ^ (2 * (n + 1)) +
                    u ^ (2 * (n + 1) - 2) := by rw [hmulpow]
                _ = 3 * u ^ (2 * (n + 1)) + 3 * u ^ 2 +
                    u ^ (2 * (n + 1) - 2) + 1 := by ring
            rw [hEq]
            linarith
          have hAstep : |pEven (n + 1 + 1) y| ≤
              (10 : ℝ) ^ (n + 1 + 1) * (1 + u ^ (2 * (n + 1 + 1) - 2)) := by
            have hsum : |pEven (n + 1 + 1) y| ≤
                |(y ^ 2 + 1) * pEven (n + 1) y| + |y ^ (2 * (n + 1))| +
                  |2 * y * pOdd (n + 1) y| := by
              rw [pEven_succ]
              calc
                |(y ^ 2 + 1) * pEven (n + 1) y + y ^ (2 * (n + 1)) +
                    2 * y * pOdd (n + 1) y|
                  ≤ |(y ^ 2 + 1) * pEven (n + 1) y + y ^ (2 * (n + 1))| +
                      |2 * y * pOdd (n + 1) y| := abs_add_le _ _
                _ ≤ |(y ^ 2 + 1) * pEven (n + 1) y| +
                      |y ^ (2 * (n + 1))| + |2 * y * pOdd (n + 1) y| := by
                      linarith [abs_add_le ((y ^ 2 + 1) * pEven (n + 1) y) (y ^ (2 * (n + 1)))]
            have ht1 : |(y ^ 2 + 1) * pEven (n + 1) y| ≤
                (u ^ 2 + 1) * ((10 : ℝ) ^ (n + 1) * (1 + u ^ (2 * (n + 1) - 2))) := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2 + 1), hy2]
              exact mul_le_mul_of_nonneg_left hA (by positivity)
            have ht2 : |y ^ (2 * (n + 1))| ≤ 1 + u ^ (2 * (n + 1)) := by
              rw [hpow_abs]
              linarith [hqnonneg]
            have ht3 : |2 * y * pOdd (n + 1) y| ≤
                2 * u * ((10 : ℝ) ^ (n + 1) * u * (1 + u ^ (2 * (n + 1) - 2))) := by
              rw [show 2 * y * pOdd (n + 1) y = (2 * y) * pOdd (n + 1) y by ring, abs_mul,
                abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have h2u : |y| = u := rfl
              rw [h2u]
              exact mul_le_mul_of_nonneg_left hB (by positivity)
            have hbound : |pEven (n + 1 + 1) y| ≤
                (u ^ 2 + 1) * ((10 : ℝ) ^ (n + 1) * (1 + u ^ (2 * (n + 1) - 2))) +
                  (1 + u ^ (2 * (n + 1))) +
                  2 * u * ((10 : ℝ) ^ (n + 1) * u * (1 + u ^ (2 * (n + 1) - 2))) :=
              hsum.trans (by linarith [ht1, ht2, ht3])
            have hrearr : (u ^ 2 + 1) * ((10 : ℝ) ^ (n + 1) * (1 + u ^ (2 * (n + 1) - 2))) +
                (1 + u ^ (2 * (n + 1))) +
                2 * u * ((10 : ℝ) ^ (n + 1) * u * (1 + u ^ (2 * (n + 1) - 2))) =
                (10 : ℝ) ^ (n + 1) *
                  ((u ^ 2 + 1) * (1 + u ^ (2 * (n + 1) - 2)) +
                    2 * u * (u * (1 + u ^ (2 * (n + 1) - 2)))) +
                  (1 + u ^ (2 * (n + 1))) := by ring
            have hCmul : (10 : ℝ) ^ (n + 1) *
                  ((u ^ 2 + 1) * (1 + u ^ (2 * (n + 1) - 2)) +
                    2 * u * (u * (1 + u ^ (2 * (n + 1) - 2)))) ≤
                (10 : ℝ) ^ (n + 1) * (8 * (1 + u ^ (2 * (n + 1)))) :=
              mul_le_mul_of_nonneg_left hbracketA hCnonneg
            have hfinal : (10 : ℝ) ^ (n + 1) * (8 * (1 + u ^ (2 * (n + 1)))) +
                  (1 + u ^ (2 * (n + 1))) ≤
                (10 : ℝ) ^ (n + 1 + 1) * (1 + u ^ (2 * (n + 1 + 1) - 2)) := by
              rw [pow_succ (10 : ℝ) (n + 1)]
              rw [show 2 * (n + 1 + 1) - 2 = 2 * (n + 1) by omega]
              have hprod : 0 ≤ ((10 : ℝ) ^ (n + 1) - 1) * (1 + u ^ (2 * (n + 1))) :=
                mul_nonneg (by linarith [hCge]) (by positivity)
              nlinarith [hprod, hqnonneg, hCge]
            calc
              |pEven (n + 1 + 1) y|
                ≤ (10 : ℝ) ^ (n + 1) *
                    ((u ^ 2 + 1) * (1 + u ^ (2 * (n + 1) - 2)) +
                      2 * u * (u * (1 + u ^ (2 * (n + 1) - 2)))) +
                    (1 + u ^ (2 * (n + 1))) := by
                    rw [← hrearr]
                    exact hbound
              _ ≤ (10 : ℝ) ^ (n + 1) * (8 * (1 + u ^ (2 * (n + 1)))) +
                    (1 + u ^ (2 * (n + 1))) := by linarith [hCmul]
              _ ≤ (10 : ℝ) ^ (n + 1 + 1) * (1 + u ^ (2 * (n + 1 + 1) - 2)) := hfinal
          have hBstep : |pOdd (n + 1 + 1) y| ≤
              (10 : ℝ) ^ (n + 1 + 1) * u *
                (1 + u ^ (2 * (n + 1 + 1) - 2)) := by
            have hsum : |pOdd (n + 1 + 1) y| ≤
                |(y ^ 2 + 1) * pOdd (n + 1) y| +
                  |2 * y * (pEven (n + 1) y + y ^ (2 * (n + 1)))| := by
              rw [pOdd_succ]
              exact abs_add_le _ _
            have ht1 : |(y ^ 2 + 1) * pOdd (n + 1) y| ≤
                (u ^ 2 + 1) * ((10 : ℝ) ^ (n + 1) * u * (1 + u ^ (2 * (n + 1) - 2))) := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2 + 1), hy2]
              exact mul_le_mul_of_nonneg_left hB (by positivity)
            have ht2 : |2 * y * (pEven (n + 1) y + y ^ (2 * (n + 1)))| ≤
                2 * u * ((10 : ℝ) ^ (n + 1) * (1 + u ^ (2 * (n + 1) - 2)) +
                  u ^ (2 * (n + 1))) := by
              rw [show 2 * y * (pEven (n + 1) y + y ^ (2 * (n + 1))) =
                  (2 * y) * (pEven (n + 1) y + y ^ (2 * (n + 1))) by ring, abs_mul,
                abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have h2u : |y| = u := rfl
              rw [h2u]
              have hsumabs : |pEven (n + 1) y + y ^ (2 * (n + 1))| ≤
                  (10 : ℝ) ^ (n + 1) * (1 + u ^ (2 * (n + 1) - 2)) +
                    u ^ (2 * (n + 1)) := by
                calc
                  |pEven (n + 1) y + y ^ (2 * (n + 1))|
                    ≤ |pEven (n + 1) y| + |y ^ (2 * (n + 1))| := abs_add_le _ _
                  _ ≤ (10 : ℝ) ^ (n + 1) * (1 + u ^ (2 * (n + 1) - 2)) +
                      u ^ (2 * (n + 1)) := by
                      have h2 := hpow_abs (2 * (n + 1))
                      rw [h2]
                      linarith [hA]
              exact mul_le_mul_of_nonneg_left hsumabs (by positivity)
            have hbracketB :
                (u ^ 2 + 3) * (1 + u ^ (2 * (n + 1) - 2)) ≤
                  8 * (1 + u ^ (2 * (n + 1))) := by
              have hEq : (u ^ 2 + 3) * (1 + u ^ (2 * (n + 1) - 2)) =
                  u ^ 2 + u ^ (2 * (n + 1)) + 3 +
                    3 * u ^ (2 * (n + 1) - 2) := by
                calc
                  _ = u ^ 2 + 3 + (u ^ 2 * u ^ (2 * (n + 1) - 2)) +
                      3 * u ^ (2 * (n + 1) - 2) := by ring
                  _ = u ^ 2 + 3 + u ^ (2 * (n + 1)) +
                      3 * u ^ (2 * (n + 1) - 2) := by rw [hmulpow]
                  _ = u ^ 2 + u ^ (2 * (n + 1)) + 3 +
                      3 * u ^ (2 * (n + 1) - 2) := by ring
              rw [hEq]
              linarith
            have hrearr :
                (u ^ 2 + 1) * ((10 : ℝ) ^ (n + 1) * u * (1 + u ^ (2 * (n + 1) - 2))) +
                  2 * u * ((10 : ℝ) ^ (n + 1) * (1 + u ^ (2 * (n + 1) - 2)) +
                    u ^ (2 * (n + 1))) =
                (10 : ℝ) ^ (n + 1) * u *
                    ((u ^ 2 + 3) * (1 + u ^ (2 * (n + 1) - 2))) +
                  2 * u * u ^ (2 * (n + 1)) := by ring
            have hCmul : (10 : ℝ) ^ (n + 1) * u *
                    ((u ^ 2 + 3) * (1 + u ^ (2 * (n + 1) - 2))) ≤
                (10 : ℝ) ^ (n + 1) * u * (8 * (1 + u ^ (2 * (n + 1)))) := by
              gcongr
            have hfinal : (10 : ℝ) ^ (n + 1) * u * (8 * (1 + u ^ (2 * (n + 1)))) +
                  2 * u * u ^ (2 * (n + 1)) ≤
                (10 : ℝ) ^ (n + 1 + 1) * u *
                  (1 + u ^ (2 * (n + 1 + 1) - 2)) := by
              rw [pow_succ (10 : ℝ) (n + 1)]
              rw [show 2 * (n + 1 + 1) - 2 = 2 * (n + 1) by omega]
              have hprod : 0 ≤ ((10 : ℝ) ^ (n + 1) - 1) * u ^ (2 * (n + 1)) :=
                mul_nonneg (by linarith [hCge]) hqnonneg
              have hq1 : 0 ≤ u * u ^ (2 * (n + 1)) := mul_nonneg hu0 hqnonneg
              nlinarith [hCge, hu0, hqnonneg, hq1, hprod]
            have hstep1 : |pOdd (n + 1 + 1) y| ≤
                (u ^ 2 + 1) * ((10 : ℝ) ^ (n + 1) * u * (1 + u ^ (2 * (n + 1) - 2))) +
                  2 * u * ((10 : ℝ) ^ (n + 1) * (1 + u ^ (2 * (n + 1) - 2)) +
                    u ^ (2 * (n + 1))) := by
              exact le_trans hsum (by linarith [ht1, ht2])
            have hstep2 :
                (u ^ 2 + 1) * ((10 : ℝ) ^ (n + 1) * u * (1 + u ^ (2 * (n + 1) - 2))) +
                  2 * u * ((10 : ℝ) ^ (n + 1) * (1 + u ^ (2 * (n + 1) - 2)) +
                    u ^ (2 * (n + 1))) =
                (10 : ℝ) ^ (n + 1) * u *
                    ((u ^ 2 + 3) * (1 + u ^ (2 * (n + 1) - 2))) +
                  2 * u * u ^ (2 * (n + 1)) := by
              exact hrearr
            have hstep3 :
                (10 : ℝ) ^ (n + 1) * u *
                    ((u ^ 2 + 3) * (1 + u ^ (2 * (n + 1) - 2))) +
                  2 * u * u ^ (2 * (n + 1)) ≤
                (10 : ℝ) ^ (n + 1) * u * (8 * (1 + u ^ (2 * (n + 1)))) +
                  2 * u * u ^ (2 * (n + 1)) := by linarith [hCmul]
            exact hstep1.trans ((le_of_eq hstep2).trans (hstep3.trans hfinal))
          constructor
          · simpa [hu] using hAstep
          · simpa [hu] using hBstep

private lemma pOdd_nonpos_of_nonpos (m : ℕ) {y : ℝ} (hy : y ≤ 0) : pOdd m y ≤ 0 := by
  unfold pOdd
  have hsq : (y + 1) ^ 2 ≤ (y - 1) ^ 2 := by nlinarith
  have hpow : ((y + 1) ^ 2) ^ m ≤ ((y - 1) ^ 2) ^ m :=
    pow_le_pow_left₀ (sq_nonneg _) hsq m
  have h1 : (y + 1) ^ (2 * m) = ((y + 1) ^ 2) ^ m := by rw [pow_mul]
  have h2 : (y - 1) ^ (2 * m) = ((y - 1) ^ 2) ^ m := by rw [pow_mul]
  rw [h1, h2]
  linarith

private lemma oneStep_delta_le (m x a : ℕ) (hm : 1 ≤ m) :
    qUp x * (((((x : ℝ) - (a : ℝ)) + 1) ^ (2 * m))) +
        qDown x * (((((x : ℝ) - (a : ℝ)) - 1) ^ (2 * m))) -
        ((((x : ℝ) - (a : ℝ)) ^ (2 * m))) ≤
      2 * (10 : ℝ) ^ m * (1 + ((x : ℝ) - (a : ℝ)) ^ (2 * (m - 1))) := by
  set y : ℝ := (x : ℝ) - (a : ℝ) with hydef
  set u : ℝ := |y| with hu
  have hy_even : 2 * m - 2 = 2 * (m - 1) := by omega
  have hu_pow : u ^ (2 * m - 2) = y ^ (2 * (m - 1)) := by
    rw [hy_even, hu, ← abs_pow]
    apply abs_of_nonneg
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg y) _
  obtain ⟨hA, hB⟩ := pEven_pOdd_abs_le m hm y
  rw [hu_pow] at hA hB
  have hxpos : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hxne : (x : ℝ) + 1 ≠ 0 := hxpos.ne'
  have hdecomp :
      qUp x * ((y + 1) ^ (2 * m)) + qDown x * ((y - 1) ^ (2 * m)) - y ^ (2 * m) =
        pEven m y + pOdd m y / ((x : ℝ) + 1) := by
    unfold qUp qDown pEven pOdd
    field_simp [hxne]
    ring
  have hAu : |pEven m y| ≤ (10 : ℝ) ^ m * (1 + y ^ (2 * (m - 1))) := hA
  have hBu : |pOdd m y| ≤ (10 : ℝ) ^ m * u * (1 + y ^ (2 * (m - 1))) := hB
  have hnonneg_y : 0 ≤ y ^ (2 * (m - 1)) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg y) _
  have hBdiv : pOdd m y / ((x : ℝ) + 1) ≤
      (10 : ℝ) ^ m * (1 + y ^ (2 * (m - 1))) := by
    by_cases hy : 0 ≤ y
    · have hyu : u = y := by rw [hu, abs_of_nonneg hy]
      have hle_y : y ≤ (x : ℝ) + 1 := by
        rw [hydef]
        have ha0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
        linarith
      calc
        pOdd m y / ((x : ℝ) + 1) ≤ |pOdd m y| / ((x : ℝ) + 1) :=
          div_le_div_of_nonneg_right (le_abs_self _) hxpos.le
        _ ≤ ((10 : ℝ) ^ m * u * (1 + y ^ (2 * (m - 1)))) / ((x : ℝ) + 1) :=
          div_le_div_of_nonneg_right hBu hxpos.le
        _ = (10 : ℝ) ^ m * (1 + y ^ (2 * (m - 1))) * (y / ((x : ℝ) + 1)) := by
          rw [hyu]
          ring
        _ ≤ (10 : ℝ) ^ m * (1 + y ^ (2 * (m - 1))) * 1 := by
          have hposmul : 0 ≤ (10 : ℝ) ^ m * (1 + y ^ (2 * (m - 1))) := by positivity
          exact mul_le_mul_of_nonneg_left ((div_le_one hxpos).mpr hle_y) hposmul
        _ = (10 : ℝ) ^ m * (1 + y ^ (2 * (m - 1))) := by ring
    · have hyneg : y < 0 := lt_of_not_ge hy
      have hodd : pOdd m y ≤ 0 := pOdd_nonpos_of_nonpos m hyneg.le
      have hdiv : pOdd m y / ((x : ℝ) + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hodd hxpos.le
      have hpow10 : (0 : ℝ) < (10 : ℝ) ^ m := by positivity
      have hnn : 0 ≤ (10 : ℝ) ^ m * (1 + y ^ (2 * (m - 1))) := by
        nlinarith [hnonneg_y, hpow10]
      linarith
  have htot : pEven m y + pOdd m y / ((x : ℝ) + 1) ≤
      2 * (10 : ℝ) ^ m * (1 + y ^ (2 * (m - 1))) := by
    have hA' : pEven m y ≤ (10 : ℝ) ^ m * (1 + y ^ (2 * (m - 1))) :=
      (le_abs_self _).trans hAu
    have hnn : 0 ≤ (10 : ℝ) ^ m * (1 + y ^ (2 * (m - 1))) := by positivity
    linarith
  calc
    qUp x * ((y + 1) ^ (2 * m)) + qDown x * ((y - 1) ^ (2 * m)) - y ^ (2 * m)
      = pEven m y + pOdd m y / ((x : ℝ) + 1) := hdecomp
    _ ≤ 2 * (10 : ℝ) ^ m * (1 + y ^ (2 * (m - 1))) := htot
    _ = 2 * (10 : ℝ) ^ m * (1 + ((x : ℝ) - (a : ℝ)) ^ (2 * (m - 1))) := by
      rw [hydef]

private noncomputable def momentBound : ℕ → ℝ
  | 0 => 1
  | m + 1 => 2 * (10 : ℝ) ^ (m + 1) * (1 + momentBound m)

private lemma momentBound_pos (m : ℕ) : 0 < momentBound m := by
  induction m with
  | zero => simp [momentBound]
  | succ m ih =>
      simp only [momentBound]
      positivity

private lemma moment_zero (k a : ℕ) : moment 0 k a = 1 := by
  unfold moment
  simpa using q_sum k a

private lemma pow_succ_sub_ge (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ m ≤ ((k : ℝ) + 1) ^ (m + 1) - (k : ℝ) ^ (m + 1) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hkm0 : (0 : ℝ) ≤ (k : ℝ) ^ m := pow_nonneg hk0 m
  have hb : (k : ℝ) ^ m ≤ ((k : ℝ) + 1) ^ m :=
    pow_le_pow_left₀ hk0 (by linarith) m
  have hmain : (k : ℝ) ^ (m + 1) + (k : ℝ) ^ m ≤ ((k : ℝ) + 1) ^ (m + 1) := by
    calc
      (k : ℝ) ^ (m + 1) + (k : ℝ) ^ m
        = (k : ℝ) * (k : ℝ) ^ m + (k : ℝ) ^ m := by rw [pow_succ]; ring
      _ ≤ (k : ℝ) * ((k : ℝ) + 1) ^ m + ((k : ℝ) + 1) ^ m := by
            nlinarith [hb, hkm0, hk0]
      _ = (k : ℝ) * ((k : ℝ) + 1) ^ m + 1 * ((k : ℝ) + 1) ^ m := by ring
      _ = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ m := by ring
      _ = ((k : ℝ) + 1) ^ (m + 1) := by rw [pow_succ]; ring
  linarith

private lemma moment_succ_zero (m a : ℕ) :
    moment (m + 1) 0 a = 0 := by
  unfold moment
  apply Finset.sum_eq_zero
  intro b hb
  by_cases hba : b = a
  · subst hba
    have hpos : 2 * (m + 1) ≠ 0 := by omega
    simp [q, pathCount, hpos]
  · have hpc : pathCount 0 a b = 0 := by
      simp [pathCount, Ne.symm hba]
    simp [q, hpc]

private lemma moment_le (m k a : ℕ) :
    moment m k a ≤ momentBound m * (k : ℝ) ^ m := by
  induction m generalizing k a with
  | zero =>
      rw [moment_zero]
      simp [momentBound]
  | succ m ih =>
      induction k generalizing a with
      | zero =>
          rw [moment_succ_zero m a]
          simp [zero_pow (Nat.succ_ne_zero m)]
      | succ k ihk =>
          rw [Nat.cast_add, Nat.cast_one]
          have hstep := moment_succ (m + 1) k a
          have hdelta (x : ℕ) :
              qUp x * (((((x : ℝ) - (a : ℝ)) + 1) ^ (2 * (m + 1)))) +
                  qDown x * (((((x : ℝ) - (a : ℝ)) - 1) ^ (2 * (m + 1)))) -
                  ((x : ℝ) - (a : ℝ)) ^ (2 * (m + 1)) ≤
                2 * (10 : ℝ) ^ (m + 1) *
                  (1 + ((x : ℝ) - (a : ℝ)) ^ (2 * ((m + 1) - 1))) :=
            oneStep_delta_le (m + 1) x a (by omega)
          have hinner (x : ℕ) :
              qUp x * (((((x : ℝ) - (a : ℝ)) + 1) ^ (2 * (m + 1)))) +
                  qDown x * (((((x : ℝ) - (a : ℝ)) - 1) ^ (2 * (m + 1)))) =
                ((x : ℝ) - (a : ℝ)) ^ (2 * (m + 1)) +
                  (qUp x * (((((x : ℝ) - (a : ℝ)) + 1) ^ (2 * (m + 1)))) +
                    qDown x * (((((x : ℝ) - (a : ℝ)) - 1) ^ (2 * (m + 1)))) -
                    ((x : ℝ) - (a : ℝ)) ^ (2 * (m + 1))) := by ring
          have hsplit :
              moment (m + 1) (k + 1) a =
                moment (m + 1) k a +
                  ∑ x ∈ range (a + k + 1), q k a x *
                    (qUp x * (((((x : ℝ) - (a : ℝ)) + 1) ^ (2 * (m + 1)))) +
                      qDown x * (((((x : ℝ) - (a : ℝ)) - 1) ^ (2 * (m + 1)))) -
                      ((x : ℝ) - (a : ℝ)) ^ (2 * (m + 1))) := by
            rw [hstep]
            unfold moment
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x _
            rw [hinner x]
            ring
          have hsum_delta :
              ∑ x ∈ range (a + k + 1), q k a x *
                    (qUp x * (((((x : ℝ) - (a : ℝ)) + 1) ^ (2 * (m + 1)))) +
                      qDown x * (((((x : ℝ) - (a : ℝ)) - 1) ^ (2 * (m + 1)))) -
                      ((x : ℝ) - (a : ℝ)) ^ (2 * (m + 1))) ≤
                2 * (10 : ℝ) ^ (m + 1) * (1 + momentBound m * (k : ℝ) ^ m) := by
            have hexp : 2 * ((m + 1) - 1) = 2 * m := by omega
            have hterm : ∀ x ∈ range (a + k + 1),
                q k a x *
                    (qUp x * (((((x : ℝ) - (a : ℝ)) + 1) ^ (2 * (m + 1)))) +
                      qDown x * (((((x : ℝ) - (a : ℝ)) - 1) ^ (2 * (m + 1)))) -
                      ((x : ℝ) - (a : ℝ)) ^ (2 * (m + 1))) ≤
                  q k a x * (2 * (10 : ℝ) ^ (m + 1) *
                    (1 + ((x : ℝ) - (a : ℝ)) ^ (2 * m))) := by
              intro x _
              have hd := hdelta x
              rw [show 2 * ((m + 1) - 1) = 2 * m by omega] at hd
              exact mul_le_mul_of_nonneg_left hd (q_nonneg k a x)
            have hE1 :
                (∑ x ∈ range (a + k + 1), q k a x * (2 * (10 : ℝ) ^ (m + 1) *
                    (1 + ((x : ℝ) - (a : ℝ)) ^ (2 * m)))) =
                  2 * (10 : ℝ) ^ (m + 1) *
                    ((∑ x ∈ range (a + k + 1), q k a x) + moment m k a) := by
              calc
                (∑ x ∈ range (a + k + 1), q k a x * (2 * (10 : ℝ) ^ (m + 1) *
                    (1 + ((x : ℝ) - (a : ℝ)) ^ (2 * m))))
                  = 2 * (10 : ℝ) ^ (m + 1) *
                      ∑ x ∈ range (a + k + 1), (q k a x *
                        (1 + ((x : ℝ) - (a : ℝ)) ^ (2 * m))) := by
                        have hC : 2 * (10 : ℝ) ^ (m + 1) =
                            (2 : ℝ) * (10 : ℝ) ^ (m + 1) := rfl
                        calc
                          ∑ x ∈ range (a + k + 1), q k a x * (2 * (10 : ℝ) ^ (m + 1) *
                              (1 + ((x : ℝ) - (a : ℝ)) ^ (2 * m)))
                            = ∑ x ∈ range (a + k + 1), (2 * (10 : ℝ) ^ (m + 1)) *
                                (q k a x * (1 + ((x : ℝ) - (a : ℝ)) ^ (2 * m))) := by
                                apply Finset.sum_congr rfl
                                intro x _
                                ring
                          _ = (2 * (10 : ℝ) ^ (m + 1)) *
                                ∑ x ∈ range (a + k + 1), (q k a x *
                                  (1 + ((x : ℝ) - (a : ℝ)) ^ (2 * m))) := by
                                rw [Finset.mul_sum]
                _ = 2 * (10 : ℝ) ^ (m + 1) *
                      ((∑ x ∈ range (a + k + 1), q k a x) +
                        ∑ x ∈ range (a + k + 1), q k a x *
                          (((x : ℝ) - (a : ℝ)) ^ (2 * m))) := by
                      congr 1
                      simp_rw [mul_add, Finset.sum_add_distrib, mul_one]
                _ = 2 * (10 : ℝ) ^ (m + 1) *
                      ((∑ x ∈ range (a + k + 1), q k a x) + moment m k a) := by
                      rfl
            calc
              ∑ x ∈ range (a + k + 1), q k a x *
                    (qUp x * (((((x : ℝ) - (a : ℝ)) + 1) ^ (2 * (m + 1)))) +
                      qDown x * (((((x : ℝ) - (a : ℝ)) - 1) ^ (2 * (m + 1)))) -
                      ((x : ℝ) - (a : ℝ)) ^ (2 * (m + 1)))
                ≤ ∑ x ∈ range (a + k + 1), q k a x * (2 * (10 : ℝ) ^ (m + 1) *
                    (1 + ((x : ℝ) - (a : ℝ)) ^ (2 * m))) := Finset.sum_le_sum hterm
              _ = 2 * (10 : ℝ) ^ (m + 1) *
                    ((∑ x ∈ range (a + k + 1), q k a x) + moment m k a) := hE1
              _ = 2 * (10 : ℝ) ^ (m + 1) * (1 + moment m k a) := by rw [q_sum]
              _ ≤ 2 * (10 : ℝ) ^ (m + 1) * (1 + momentBound m * (k : ℝ) ^ m) := by
                    have h := ih k a
                    gcongr
          have hK : momentBound (m + 1) =
              2 * (10 : ℝ) ^ (m + 1) * (1 + momentBound m) := by simp [momentBound]
          have hKpos : 0 < momentBound (m + 1) := momentBound_pos (m + 1)
          calc
            moment (m + 1) (k + 1) a
              = moment (m + 1) k a +
                  ∑ x ∈ range (a + k + 1), q k a x *
                    (qUp x * (((((x : ℝ) - (a : ℝ)) + 1) ^ (2 * (m + 1)))) +
                      qDown x * (((((x : ℝ) - (a : ℝ)) - 1) ^ (2 * (m + 1)))) -
                      ((x : ℝ) - (a : ℝ)) ^ (2 * (m + 1))) := hsplit
            _ ≤ momentBound (m + 1) * (k : ℝ) ^ (m + 1) +
                  2 * (10 : ℝ) ^ (m + 1) * (1 + momentBound m * (k : ℝ) ^ m) :=
                  add_le_add (ihk a) hsum_delta
            _ ≤ momentBound (m + 1) * ((k : ℝ) + 1) ^ (m + 1) := by
                  by_cases hk0 : k = 0
                  · subst hk0
                    cases m with
                    | zero =>
                        rw [hK]
                        norm_num [momentBound]
                    | succ m =>
                        rw [hK]
                        have hmpos : 0 < momentBound (m + 1) := momentBound_pos (m + 1)
                        have hCpos : (0 : ℝ) < 2 * (10 : ℝ) ^ (m + 1 + 1) := by positivity
                        have hz1 : (0 : ℝ) ^ (m + 1 + 1) = 0 := zero_pow (by omega)
                        have hz2 : (0 : ℝ) ^ (m + 1) = 0 := zero_pow (by omega)
                        simp [hz1, hz2]
                        nlinarith [hmpos, hCpos]
                  · have hk1 : 1 ≤ k := by omega
                    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                    have hkpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ m := by
                      exact one_le_pow₀ hkR
                    have hKnonneg : 0 ≤ momentBound (m + 1) := le_of_lt hKpos
                    have hKmnonneg : 0 ≤ momentBound m := le_of_lt (momentBound_pos m)
                    have hinc :
                        2 * (10 : ℝ) ^ (m + 1) * (1 + momentBound m * (k : ℝ) ^ m) ≤
                          momentBound (m + 1) * (k : ℝ) ^ m := by
                      rw [hK]
                      have hfactor : 1 + momentBound m * (k : ℝ) ^ m ≤
                          (1 + momentBound m) * (k : ℝ) ^ m := by nlinarith
                      have hCnonneg : 0 ≤ 2 * (10 : ℝ) ^ (m + 1) := by positivity
                      calc
                        2 * (10 : ℝ) ^ (m + 1) * (1 + momentBound m * (k : ℝ) ^ m)
                          ≤ 2 * (10 : ℝ) ^ (m + 1) * ((1 + momentBound m) * (k : ℝ) ^ m) := by
                              exact mul_le_mul_of_nonneg_left hfactor hCnonneg
                        _ = momentBound (m + 1) * (k : ℝ) ^ m := by rw [hK]; ring
                    have hdiff := pow_succ_sub_ge m hk1
                    have hmuldiff : momentBound (m + 1) * (k : ℝ) ^ m ≤
                        momentBound (m + 1) * (((k : ℝ) + 1) ^ (m + 1) - (k : ℝ) ^ (m + 1)) :=
                      mul_le_mul_of_nonneg_left hdiff hKnonneg
                    nlinarith [hinc, hmuldiff, hKnonneg, hKpos]

private lemma neg_pow_two_mul (m : ℕ) (x : ℝ) : (-x) ^ (2 * m) = x ^ (2 * m) := by
  rw [pow_mul, pow_mul]
  congr 1
  ring

private lemma pow_two_mul_nonneg (m : ℕ) (x : ℝ) : 0 ≤ x ^ (2 * m) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg x) m

private lemma sub_pow_eq (m : ℕ) (a b : ℕ) :
    ((a : ℝ) - (b : ℝ)) ^ (2 * m) = ((b : ℝ) - (a : ℝ)) ^ (2 * m) := by
  have h : (a : ℝ) - (b : ℝ) = -((b : ℝ) - (a : ℝ)) := by ring
  rw [h, neg_pow_two_mul]

private noncomputable def momentSum (n i j m : ℕ) : ℝ :=
  ∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1),
    (((pathCount i 0 a * pathCount (j - i) a b * pathCount (2 * n - j) b 0 : ℕ)) : ℝ) *
      ((a : ℝ) - (b : ℝ)) ^ (2 * m)

private lemma q_mul_q2 {i j a b : ℕ} (hij : i ≤ j) :
    q i 0 a * q (j - i) a b * (2 : ℝ) ^ j =
      (((pathCount i 0 a * pathCount (j - i) a b : ℕ)) : ℝ) * ((b : ℝ) + 1) := by
  unfold q
  have ha : (a : ℝ) + 1 ≠ 0 := by positivity
  have hpow : ((2 : ℝ)⁻¹) ^ i * ((2 : ℝ)⁻¹) ^ (j - i) * (2 : ℝ) ^ j = 1 := by
    rw [← pow_add]
    have hij' : i + (j - i) = j := by omega
    rw [hij', ← mul_pow]
    norm_num
  push_cast
  calc
    ↑(pathCount i 0 a) * ((2 : ℝ)⁻¹) ^ i * (↑a + 1) /
          (↑0 + 1) *
        (↑(pathCount (j - i) a b) * ((2 : ℝ)⁻¹) ^ (j - i) * (↑b + 1) / (↑a + 1)) *
        (2 : ℝ) ^ j
      = ↑(pathCount i 0 a) * ↑(pathCount (j - i) a b) * (↑b + 1) *
          ((((2 : ℝ)⁻¹) ^ i * ((2 : ℝ)⁻¹) ^ (j - i)) * (2 : ℝ) ^ j) := by
          field_simp [ha]
          ring
    _ = ↑(pathCount i 0 a) * ↑(pathCount (j - i) a b) * (↑b + 1) := by
          rw [hpow, mul_one]

private lemma term_le_density {n i j a b m : ℕ} (hn : 1 ≤ n) (hij : i ≤ j) (hjn : j ≤ n) :
    (((pathCount i 0 a * pathCount (j - i) a b * pathCount (2 * n - j) b 0 : ℕ)) : ℝ) *
        ((a : ℝ) - (b : ℝ)) ^ (2 * m) ≤
      4 * (pathCount (2 * n) 0 0 : ℝ) *
        (q i 0 a * q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m)) := by
  set Z : ℝ := (pathCount (2 * n) 0 0 : ℝ) with hZ
  set N1 : ℕ := pathCount i 0 a with hN1
  set N2 : ℕ := pathCount (j - i) a b with hN2
  set N3 : ℕ := pathCount (2 * n - j) b 0 with hN3
  have hden : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hq := q_mul_q2 (i := i) (j := j) (a := a) (b := b) hij
  have hN12 : ((N1 * N2 : ℕ) : ℝ) =
      q i 0 a * q (j - i) a b * (2 : ℝ) ^ j / ((b : ℝ) + 1) := by
    rw [eq_div_iff hden.ne']
    linarith [hq]
  have hdens : (N3 : ℝ) * (2 : ℝ) ^ j ≤ 4 * ((b : ℝ) + 1) * Z := density_core hn hjn (b := b)
  have hdens' : ((N3 : ℝ) * (2 : ℝ) ^ j) / ((b : ℝ) + 1) ≤ 4 * Z := by
    rw [div_le_iff₀ hden]
    linarith [hdens]
  have hN123 : ((N1 * N2 * N3 : ℕ) : ℝ) =
      q i 0 a * q (j - i) a b * (((N3 : ℝ) * (2 : ℝ) ^ j) / ((b : ℝ) + 1)) := by
    push_cast
    rw [← Nat.cast_mul, hN12]
    ring
  have hqnonneg : 0 ≤ q i 0 a * q (j - i) a b :=
    mul_nonneg (q_nonneg _ _ _) (q_nonneg _ _ _)
  have hpow_nonneg : 0 ≤ ((a : ℝ) - (b : ℝ)) ^ (2 * m) := pow_two_mul_nonneg m _
  rw [hN123]
  have hstep : q i 0 a * q (j - i) a b * (((N3 : ℝ) * (2 : ℝ) ^ j) / ((b : ℝ) + 1)) ≤
      q i 0 a * q (j - i) a b * (4 * Z) :=
    mul_le_mul_of_nonneg_left hdens' hqnonneg
  have hstep2 := mul_le_mul_of_nonneg_right hstep hpow_nonneg
  calc
    q i 0 a * q (j - i) a b *
          (((N3 : ℝ) * (2 : ℝ) ^ j) / ((b : ℝ) + 1)) * ((a : ℝ) - (b : ℝ)) ^ (2 * m)
      ≤ q i 0 a * q (j - i) a b * (4 * Z) * ((a : ℝ) - (b : ℝ)) ^ (2 * m) := hstep2
    _ = 4 * Z * (q i 0 a * q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m)) := by ring

private lemma momentSum_first_half {n i j m : ℕ} (hn : 1 ≤ n) (hij : i ≤ j) (hjn : j ≤ n) :
    momentSum n i j m ≤
      4 * momentBound m * ((j : ℝ) - (i : ℝ)) ^ m * (pathCount (2 * n) 0 0 : ℝ) := by
  set Z : ℝ := (pathCount (2 * n) 0 0 : ℝ) with hZ
  have hsub : i ≤ 2 * n := by omega
  have hsum1 : momentSum n i j m ≤
      4 * Z * ∑ a ∈ range (2 * n + 1),
        q i 0 a * ∑ b ∈ range (2 * n + 1),
          q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m) := by
    unfold momentSum
    have hinner : ∀ a ∈ range (2 * n + 1),
        ∑ b ∈ range (2 * n + 1),
          (((pathCount i 0 a * pathCount (j - i) a b * pathCount (2 * n - j) b 0 : ℕ)) : ℝ) *
            ((a : ℝ) - (b : ℝ)) ^ (2 * m) ≤
        4 * Z * (q i 0 a * ∑ b ∈ range (2 * n + 1),
          q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m)) := by
      intro a _
      calc
        ∑ b ∈ range (2 * n + 1),
            (((pathCount i 0 a * pathCount (j - i) a b * pathCount (2 * n - j) b 0 : ℕ)) : ℝ) *
              ((a : ℝ) - (b : ℝ)) ^ (2 * m)
          ≤ ∑ b ∈ range (2 * n + 1),
              4 * Z * (q i 0 a * q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m)) := by
              apply Finset.sum_le_sum
              intro b _
              have h := term_le_density hn hij hjn (a := a) (b := b) (m := m)
              rw [← hZ] at h
              exact h
        _ = 4 * Z * (q i 0 a * ∑ b ∈ range (2 * n + 1),
              q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
    calc
      ∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1),
          (((pathCount i 0 a * pathCount (j - i) a b * pathCount (2 * n - j) b 0 : ℕ)) : ℝ) *
            ((a : ℝ) - (b : ℝ)) ^ (2 * m)
        ≤ ∑ a ∈ range (2 * n + 1),
            4 * Z * (q i 0 a * ∑ b ∈ range (2 * n + 1),
              q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m)) :=
            Finset.sum_le_sum hinner
      _ = 4 * Z * ∑ a ∈ range (2 * n + 1),
            q i 0 a * ∑ b ∈ range (2 * n + 1),
              q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m) := by
            rw [Finset.mul_sum]
  have houter : ∑ a ∈ range (2 * n + 1),
        q i 0 a * ∑ b ∈ range (2 * n + 1),
          q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m) ≤
      momentBound m * ((j : ℝ) - (i : ℝ)) ^ m := by
    have h1 : ∑ a ∈ range (2 * n + 1),
          q i 0 a * ∑ b ∈ range (2 * n + 1),
            q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m) =
        ∑ a ∈ range (i + 1),
          q i 0 a * ∑ b ∈ range (2 * n + 1),
            q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m) := by
      have h := sum_q_range (k := i) (a := 0) (N := 2 * n) (by omega)
        (fun a => ∑ b ∈ range (2 * n + 1), q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m))
      simpa using h
    have h2 : ∀ a ∈ range (i + 1),
        ∑ b ∈ range (2 * n + 1),
            q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m) =
          moment m (j - i) a := by
      intro a ha
      have hai : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
      have h := sum_q_range (k := j - i) (a := a) (N := 2 * n) (by omega)
        (fun b => ((a : ℝ) - (b : ℝ)) ^ (2 * m))
      calc
        ∑ b ∈ range (2 * n + 1),
            q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m)
          = ∑ b ∈ range (a + (j - i) + 1),
              q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m) := h
        _ = ∑ b ∈ range (a + (j - i) + 1),
              q (j - i) a b * ((b : ℝ) - (a : ℝ)) ^ (2 * m) := by
              apply Finset.sum_congr rfl
              intro b _
              rw [sub_pow_eq m a b]
        _ = moment m (j - i) a := rfl
    have h3 : ∑ a ∈ range (i + 1),
          q i 0 a * ∑ b ∈ range (2 * n + 1),
            q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m) ≤
        ∑ a ∈ range (i + 1),
          q i 0 a * (momentBound m * ((j - i : ℕ) : ℝ) ^ m) := by
      apply Finset.sum_le_sum
      intro a ha
      have hai : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
      rw [h2 a ha]
      exact mul_le_mul_of_nonneg_left (moment_le m (j - i) a) (q_nonneg i 0 a)
    calc
      ∑ a ∈ range (2 * n + 1),
          q i 0 a * ∑ b ∈ range (2 * n + 1),
            q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m)
        = ∑ a ∈ range (i + 1),
          q i 0 a * ∑ b ∈ range (2 * n + 1),
            q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m) := h1
      _ ≤ ∑ a ∈ range (i + 1),
          q i 0 a * (momentBound m * ((j - i : ℕ) : ℝ) ^ m) := h3
      _ = momentBound m * ((j - i : ℕ) : ℝ) ^ m * ∑ a ∈ range (i + 1), q i 0 a := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ = momentBound m * ((j - i : ℕ) : ℝ) ^ m := by
          have hqsum : ∑ a ∈ range (i + 1), q i 0 a = 1 := by
            have h := q_sum i 0
            simpa using h
          rw [hqsum, mul_one]
      _ = momentBound m * ((j : ℝ) - (i : ℝ)) ^ m := by
          have hji : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) :=
            Nat.cast_sub hij
          rw [hji]
  calc
    momentSum n i j m
      ≤ 4 * Z * ∑ a ∈ range (2 * n + 1),
          q i 0 a * ∑ b ∈ range (2 * n + 1),
            q (j - i) a b * ((a : ℝ) - (b : ℝ)) ^ (2 * m) := hsum1
    _ ≤ 4 * Z * (momentBound m * ((j : ℝ) - (i : ℝ)) ^ m) := by
          have hZnonneg : 0 ≤ 4 * Z := by
            have hpc : 0 ≤ Z := by rw [hZ]; positivity
            positivity
          exact mul_le_mul_of_nonneg_left houter hZnonneg
    _ = 4 * momentBound m * ((j : ℝ) - (i : ℝ)) ^ m * Z := by ring

private lemma momentSum_symm {n i j m : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n) :
    momentSum n i j m = momentSum n (2 * n - j) (2 * n - i) m := by
  unfold momentSum
  have hji : (2 * n - i) - (2 * n - j) = j - i := by omega
  have hi : 2 * n - (2 * n - i) = i := by omega
  rw [hji, hi]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  push_cast
  rw [pathCount_comm (2 * n - j) 0 b, pathCount_comm (j - i) b a, pathCount_comm i a 0]
  rw [sub_pow_eq m b a]
  ring

private noncomputable def momentTerm (n i j m a b : ℕ) : ℝ :=
  ((pathCount i 0 a : ℝ) * (pathCount (j - i) a b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
    ((a : ℝ) - (b : ℝ)) ^ (2 * m)

private lemma momentSum_eq_casts (n i j m : ℕ) :
    momentSum n i j m =
      ∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1), momentTerm n i j m a b := by
  unfold momentSum momentTerm
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  push_cast
  ring

private lemma sum_range_pathCount_mul (k a N : ℕ) (h : a + k ≤ N) (f : ℕ → ℝ) :
    ∑ b ∈ range (N + 1), (pathCount k a b : ℝ) * f b =
      ∑ b ∈ range (a + k + 1), (pathCount k a b : ℝ) * f b := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro b hbN hbnot
  have hlt : a + k < b := by
    simp only [mem_range] at hbN hbnot
    omega
  simp [pathCount_eq_zero_of_lt hlt]

private lemma momentSum_middle {n i j m : ℕ} (hin : i < n) (hnj : n < j) (hj : j ≤ 2 * n) :
    momentSum n i j m ≤
      (2 : ℝ) ^ (2 * m - 1) * (momentSum n i n m + momentSum n n j m) := by
  set c : ℝ := (2 : ℝ) ^ ((2 * m) - 1) with hc
  rw [momentSum_eq_casts n i j m, momentSum_eq_casts n i n m, momentSum_eq_casts n n j m]
  -- restrict a to range (i+1)
  have hArestrict :
      (∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1), momentTerm n i j m a b) =
        ∑ a ∈ range (i + 1), ∑ b ∈ range (2 * n + 1), momentTerm n i j m a b := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro a ha ha_not
    have hlt : i < a := by
      simp only [mem_range] at ha ha_not
      omega
    apply Finset.sum_eq_zero
    intro b _
    have hp : pathCount i 0 a = 0 :=
      pathCount_eq_zero_of_lt (k := i) (a := 0) (b := a) (by omega)
    simp [momentTerm, hp]
  rw [hArestrict]
  -- insert time n
  have hsub : ∀ a ∈ range (i + 1), ∀ b ∈ range (2 * n + 1),
      momentTerm n i j m a b =
        ∑ d ∈ range (a + (n - i) + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((a : ℝ) - (b : ℝ)) ^ (2 * m) := by
    intro a ha b hb
    unfold momentTerm
    have hNsplit : pathCount (j - i) a b =
        ∑ d ∈ range (a + (n - i) + 1),
          pathCount (n - i) a d * pathCount (j - n) d b := by
      rw [show j - i = (n - i) + (j - n) by omega]
      exact pathCount_add (n - i) (j - n) a b
    rw [hNsplit]
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hstep2 :
      (∑ a ∈ range (i + 1), ∑ b ∈ range (2 * n + 1), momentTerm n i j m a b) =
        ∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((a : ℝ) - (b : ℝ)) ^ (2 * m) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_congr rfl (fun b hb => hsub a ha b hb)]
    rw [Finset.sum_comm]
  rw [hstep2]
  -- convexity step
  have hconv : ∀ a ∈ range (i + 1), ∀ d ∈ range (a + (n - i) + 1),
      ∀ b ∈ range (2 * n + 1),
        ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
          (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
          ((a : ℝ) - (b : ℝ)) ^ (2 * m) ≤
        c * ((((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((a : ℝ) - (d : ℝ)) ^ (2 * m)) +
          (((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((d : ℝ) - (b : ℝ)) ^ (2 * m))) := by
    intro a _ d _ b _
    have hprod_nonneg : 0 ≤ (pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
        (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ) := by positivity
    have hbase : (a : ℝ) - (b : ℝ) = ((a : ℝ) - (d : ℝ)) + ((d : ℝ) - (b : ℝ)) := by ring
    rw [hbase]
    have heven : Even (2 * m) := ⟨m, by omega⟩
    have hpow := heven.add_pow_le (a := (a : ℝ) - (d : ℝ)) (b := (d : ℝ) - (b : ℝ))
    have hpow' : (((a : ℝ) - (d : ℝ)) + ((d : ℝ) - (b : ℝ))) ^ (2 * m) ≤
        c * (((a : ℝ) - (d : ℝ)) ^ (2 * m) + ((d : ℝ) - (b : ℝ)) ^ (2 * m)) := by
      simpa [c, hc] using hpow
    calc
      ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
          (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
          (((a : ℝ) - (d : ℝ)) + ((d : ℝ) - (b : ℝ))) ^ (2 * m)
        ≤ ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            (c * (((a : ℝ) - (d : ℝ)) ^ (2 * m) + ((d : ℝ) - (b : ℝ)) ^ (2 * m))) :=
          mul_le_mul_of_nonneg_left hpow' hprod_nonneg
      _ = c * (((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((a : ℝ) - (d : ℝ)) ^ (2 * m) +
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((d : ℝ) - (b : ℝ)) ^ (2 * m)) := by ring
  -- sum the convexity inequality
  have hbound1 :
      (∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((a : ℝ) - (b : ℝ)) ^ (2 * m)) ≤
        c * ((∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((a : ℝ) - (d : ℝ)) ^ (2 * m)) +
          (∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((d : ℝ) - (b : ℝ)) ^ (2 * m))) := by
    calc
      (∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((a : ℝ) - (b : ℝ)) ^ (2 * m))
        ≤ ∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
            c * ((((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
                ((a : ℝ) - (d : ℝ)) ^ (2 * m)) +
              (((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
                (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
                ((d : ℝ) - (b : ℝ)) ^ (2 * m))) := by
            apply Finset.sum_le_sum
            intro a ha
            apply Finset.sum_le_sum
            intro d hd
            apply Finset.sum_le_sum
            intro b hb
            exact hconv a ha d hd b hb
      _ = c * ((∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((a : ℝ) - (d : ℝ)) ^ (2 * m)) +
          (∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((d : ℝ) - (b : ℝ)) ^ (2 * m))) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1 <;> (symm; simp_rw [Finset.mul_sum])
  -- identify the two sums
  have hT1 :
      (∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((a : ℝ) - (d : ℝ)) ^ (2 * m)) =
        ∑ a ∈ range (2 * n + 1), ∑ d ∈ range (2 * n + 1), momentTerm n i n m a d := by
    have hRHS : (∑ a ∈ range (2 * n + 1), ∑ d ∈ range (2 * n + 1), momentTerm n i n m a d) =
        ∑ a ∈ range (2 * n + 1), ∑ d ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount n d 0 : ℝ)) * ((a : ℝ) - (d : ℝ)) ^ (2 * m) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro d _
      unfold momentTerm
      rw [show 2 * n - n = n by omega]
    rw [hRHS]
    have hNsum : ∀ a ∈ range (i + 1), ∀ d ∈ range (a + (n - i) + 1),
        ∑ b ∈ range (2 * n + 1), (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ) =
          (pathCount n d 0 : ℝ) := by
      intro a ha d hd
      have hai : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
      have hd_le : d ≤ n := by
        have hd' : d < a + (n - i) + 1 := by simpa using hd
        omega
      have hsmall := sum_range_pathCount_mul (k := j - n) (a := d) (N := 2 * n)
        (by omega) (fun b => (pathCount (2 * n - j) b 0 : ℝ))
      have hsmall' : ∑ b ∈ range (2 * n + 1),
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ) =
          (pathCount n d 0 : ℝ) := by
        calc
          ∑ b ∈ range (2 * n + 1),
              (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)
            = ∑ b ∈ range (d + (j - n) + 1),
                (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ) := by
                simpa using hsmall
          _ = (pathCount n d 0 : ℝ) := by
                have hadd := pathCount_add (j - n) (2 * n - j) d 0
                have hsub : (j - n) + (2 * n - j) = n := by omega
                rw [hsub] at hadd
                exact_mod_cast hadd.symm
      simpa using hsmall'
    have hinnerEq : ∀ a ∈ range (i + 1),
        (∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((a : ℝ) - (d : ℝ)) ^ (2 * m)) =
          ∑ d ∈ range (a + (n - i) + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount n d 0 : ℝ)) * ((a : ℝ) - (d : ℝ)) ^ (2 * m) := by
      intro a ha
      apply Finset.sum_congr rfl
      intro d hd
      have hinner := hNsum a ha d hd
      calc
        ∑ b ∈ range (2 * n + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((a : ℝ) - (d : ℝ)) ^ (2 * m)
          = ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              ((a : ℝ) - (d : ℝ)) ^ (2 * m)) *
              ∑ b ∈ range (2 * n + 1),
                (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
        _ = ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount n d 0 : ℝ)) * ((a : ℝ) - (d : ℝ)) ^ (2 * m) := by
              rw [hinner]
              ring
    -- restrict outer a and inner d in momentSum
    have hAr : (∑ a ∈ range (2 * n + 1), ∑ d ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount n d 0 : ℝ)) * ((a : ℝ) - (d : ℝ)) ^ (2 * m)) =
        ∑ a ∈ range (i + 1), ∑ d ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount n d 0 : ℝ)) * ((a : ℝ) - (d : ℝ)) ^ (2 * m) := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
      intro a ha ha_not
      have hlt : i < a := by
        simp only [mem_range] at ha ha_not
        omega
      apply Finset.sum_eq_zero
      intro d _
      have hp : pathCount i 0 a = 0 := pathCount_eq_zero_of_lt (k := i) (a := 0) (b := a) (by omega)
      simp [hp]
    have hDr : ∀ a ∈ range (i + 1),
        (∑ d ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount n d 0 : ℝ)) * ((a : ℝ) - (d : ℝ)) ^ (2 * m)) =
        ∑ d ∈ range (a + (n - i) + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount n d 0 : ℝ)) * ((a : ℝ) - (d : ℝ)) ^ (2 * m) := by
      intro a ha
      have hai : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
      have h := sum_range_pathCount_mul (k := n - i) (a := a) (N := 2 * n)
        (by omega) (fun d => ((pathCount i 0 a : ℝ) * (pathCount n d 0 : ℝ)) *
            ((a : ℝ) - (d : ℝ)) ^ (2 * m))
      calc
        ∑ d ∈ range (2 * n + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount n d 0 : ℝ)) * ((a : ℝ) - (d : ℝ)) ^ (2 * m)
          = ∑ d ∈ range (2 * n + 1),
              (pathCount (n - i) a d : ℝ) *
                (((pathCount i 0 a : ℝ) * (pathCount n d 0 : ℝ)) *
                  ((a : ℝ) - (d : ℝ)) ^ (2 * m)) := by
              apply Finset.sum_congr rfl
              intro d _
              ring
        _ = ∑ d ∈ range (a + (n - i) + 1),
              (pathCount (n - i) a d : ℝ) *
                (((pathCount i 0 a : ℝ) * (pathCount n d 0 : ℝ)) *
                  ((a : ℝ) - (d : ℝ)) ^ (2 * m)) := by
              simpa using h
        _ = _ := by
              apply Finset.sum_congr rfl
              intro d _
              ring
    calc
      (∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((a : ℝ) - (d : ℝ)) ^ (2 * m))
        = ∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount n d 0 : ℝ)) * ((a : ℝ) - (d : ℝ)) ^ (2 * m) := by
            apply Finset.sum_congr rfl
            intro a ha
            exact hinnerEq a ha
      _ = ∑ a ∈ range (i + 1), ∑ d ∈ range (2 * n + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount n d 0 : ℝ)) * ((a : ℝ) - (d : ℝ)) ^ (2 * m) := by
            rw [Finset.sum_congr rfl (fun a ha => (hDr a ha).symm)]
      _ = ∑ a ∈ range (2 * n + 1), ∑ d ∈ range (2 * n + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount n d 0 : ℝ)) * ((a : ℝ) - (d : ℝ)) ^ (2 * m) := hAr.symm
  have hT2 :
      (∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((d : ℝ) - (b : ℝ)) ^ (2 * m)) =
        ∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1), momentTerm n n j m a b := by
    have hRHS : (∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1), momentTerm n n j m a b) =
        ∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount n 0 a : ℝ) * (pathCount (j - n) a b : ℝ) *
            (pathCount (2 * n - j) b 0 : ℝ)) * ((a : ℝ) - (b : ℝ)) ^ (2 * m) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      unfold momentTerm
      ring
    rw [hRHS]
    -- extend d range to n+1
    have hextD : ∀ a ∈ range (i + 1),
        (∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((d : ℝ) - (b : ℝ)) ^ (2 * m)) =
        ∑ d ∈ range (n + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((d : ℝ) - (b : ℝ)) ^ (2 * m) := by
      intro a ha
      have hai : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
      have h := sum_range_pathCount_mul (k := n - i) (a := a) (N := n)
        (by omega) (fun d => ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (j - n) d b : ℝ) *
            (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m))
      calc
        ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((d : ℝ) - (b : ℝ)) ^ (2 * m)
          = ∑ d ∈ range (a + (n - i) + 1), (pathCount (n - i) a d : ℝ) *
              (∑ b ∈ range (2 * n + 1), ((pathCount i 0 a : ℝ) * (pathCount (j - n) d b : ℝ) *
                (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m)) := by
              apply Finset.sum_congr rfl
              intro d _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
        _ = ∑ d ∈ range (n + 1), (pathCount (n - i) a d : ℝ) *
              (∑ b ∈ range (2 * n + 1), ((pathCount i 0 a : ℝ) * (pathCount (j - n) d b : ℝ) *
                (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m)) := h.symm
        _ = ∑ d ∈ range (n + 1), ∑ b ∈ range (2 * n + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((d : ℝ) - (b : ℝ)) ^ (2 * m) := by
              apply Finset.sum_congr rfl
              intro d _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
    -- swap a and d
    have hswap1 :
        (∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((d : ℝ) - (b : ℝ)) ^ (2 * m)) =
        ∑ a ∈ range (i + 1), ∑ d ∈ range (n + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((d : ℝ) - (b : ℝ)) ^ (2 * m) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hextD a ha
    rw [hswap1]
    rw [Finset.sum_comm]
    -- inner a sum via pathCount_add
    have hinnerA : ∀ d ∈ range (n + 1),
        (∑ a ∈ range (i + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((d : ℝ) - (b : ℝ)) ^ (2 * m)) =
        ∑ b ∈ range (2 * n + 1),
          ((pathCount n 0 d : ℝ) * (pathCount (j - n) d b : ℝ) *
            (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m) := by
      intro d hd
      have hadd := pathCount_add i (n - i) 0 d
      have hsub : i + (n - i) = n := by omega
      rw [hsub] at hadd
      have hsumA : (∑ a ∈ range (i + 1), (pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ)) =
          (pathCount n 0 d : ℝ) := by
        have hadd' := congrArg (fun x : ℕ => (x : ℝ)) hadd
        push_cast at hadd'
        rw [show 0 + i + 1 = i + 1 by omega] at hadd'
        exact hadd'.symm
      calc
        ∑ a ∈ range (i + 1), ∑ b ∈ range (2 * n + 1),
            ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
              (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
              ((d : ℝ) - (b : ℝ)) ^ (2 * m)
          = ∑ b ∈ range (2 * n + 1), ∑ a ∈ range (i + 1),
              ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
                (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
                ((d : ℝ) - (b : ℝ)) ^ (2 * m) := Finset.sum_comm
        _ = ∑ b ∈ range (2 * n + 1),
              ((pathCount n 0 d : ℝ) * (pathCount (j - n) d b : ℝ) *
                (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m) := by
              apply Finset.sum_congr rfl
              intro b _
              calc
                ∑ a ∈ range (i + 1),
                    ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
                      (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
                      ((d : ℝ) - (b : ℝ)) ^ (2 * m)
                  = (∑ a ∈ range (i + 1),
                      (pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ)) *
                      (((pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
                        ((d : ℝ) - (b : ℝ)) ^ (2 * m)) := by
                      rw [Finset.sum_mul]
                      apply Finset.sum_congr rfl
                      intro a _
                      ring
                _ = ((pathCount n 0 d : ℝ) * (pathCount (j - n) d b : ℝ) *
                      (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m) := by
                      rw [hsumA]
                      ring
    rw [Finset.sum_congr rfl (fun d hd => hinnerA d hd)]
    -- restrict d to range(n+1) in momentSum
    symm
    have hDr : (∑ d ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount n 0 d : ℝ) * (pathCount (j - n) d b : ℝ) *
            (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m)) =
        ∑ d ∈ range (n + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount n 0 d : ℝ) * (pathCount (j - n) d b : ℝ) *
            (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m) := by
      have h := sum_range_pathCount_mul (k := n) (a := 0) (N := 2 * n) (by omega)
        (fun d => ∑ b ∈ range (2 * n + 1), ((pathCount (j - n) d b : ℝ) *
          (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m))
      calc
        ∑ d ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1),
            ((pathCount n 0 d : ℝ) * (pathCount (j - n) d b : ℝ) *
              (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m)
          = ∑ d ∈ range (2 * n + 1), (pathCount n 0 d : ℝ) *
              (∑ b ∈ range (2 * n + 1), ((pathCount (j - n) d b : ℝ) *
                (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m)) := by
              apply Finset.sum_congr rfl
              intro d _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
        _ = ∑ d ∈ range (n + 1), (pathCount n 0 d : ℝ) *
              (∑ b ∈ range (2 * n + 1), ((pathCount (j - n) d b : ℝ) *
                (pathCount (2 * n - j) b 0 : ℝ)) * ((d : ℝ) - (b : ℝ)) ^ (2 * m)) := by
              simpa using h
        _ = _ := by
              apply Finset.sum_congr rfl
              intro d _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
    exact hDr
  calc
    (∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
        ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
          (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
          ((a : ℝ) - (b : ℝ)) ^ (2 * m))
      ≤ c * ((∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((a : ℝ) - (d : ℝ)) ^ (2 * m)) +
      (∑ a ∈ range (i + 1), ∑ d ∈ range (a + (n - i) + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (n - i) a d : ℝ) *
            (pathCount (j - n) d b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)) *
            ((d : ℝ) - (b : ℝ)) ^ (2 * m))) := hbound1
    _ = c * ((∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1), momentTerm n i n m a b) +
          (∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1), momentTerm n n j m a b)) := by
            rw [hT1, hT2]
    _ = (2 : ℝ) ^ (2 * m - 1) *
          ((∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1), momentTerm n i n m a b) +
            (∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1), momentTerm n n j m a b)) := by
          simp [c]

private lemma momentSum_zero {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n) :
    momentSum n i j 0 = (pathCount (2 * n) 0 0 : ℝ) := by
  rw [momentSum_eq_casts]
  have hterm : ∀ a b : ℕ, momentTerm n i j 0 a b =
      (pathCount i 0 a : ℝ) * (pathCount (j - i) a b : ℝ) *
        (pathCount (2 * n - j) b 0 : ℝ) := by
    intro a b
    unfold momentTerm
    simp
  simp_rw [hterm]
  -- restrict a
  have hA : (∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1),
        (pathCount i 0 a : ℝ) * (pathCount (j - i) a b : ℝ) *
          (pathCount (2 * n - j) b 0 : ℝ)) =
      ∑ a ∈ range (i + 1), ∑ b ∈ range (2 * n + 1),
        (pathCount i 0 a : ℝ) * (pathCount (j - i) a b : ℝ) *
          (pathCount (2 * n - j) b 0 : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro a ha ha_not
    have hlt : i < a := by
      simp only [mem_range] at ha ha_not
      omega
    apply Finset.sum_eq_zero
    intro b _
    have hp : pathCount i 0 a = 0 := pathCount_eq_zero_of_lt (k := i) (a := 0) (b := a) (by omega)
    simp [hp]
  rw [hA]
  -- inner b sum
  have hinner : ∀ a ∈ range (i + 1),
      ∑ b ∈ range (2 * n + 1),
        (pathCount i 0 a : ℝ) * (pathCount (j - i) a b : ℝ) *
          (pathCount (2 * n - j) b 0 : ℝ) =
        (pathCount i 0 a : ℝ) * (pathCount (2 * n - i) a 0 : ℝ) := by
    intro a ha
    have hai : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
    have hsmall := sum_range_pathCount_mul (k := j - i) (a := a) (N := 2 * n)
      (by omega) (fun b => (pathCount (2 * n - j) b 0 : ℝ))
    have hsumB : ∑ b ∈ range (2 * n + 1),
          (pathCount (j - i) a b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ) =
        (pathCount (2 * n - i) a 0 : ℝ) := by
      calc
        ∑ b ∈ range (2 * n + 1),
            (pathCount (j - i) a b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ)
          = ∑ b ∈ range (a + (j - i) + 1),
              (pathCount (j - i) a b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ) := hsmall
        _ = (pathCount (2 * n - i) a 0 : ℝ) := by
              have hadd := pathCount_add (j - i) (2 * n - j) a 0
              have hsub : (j - i) + (2 * n - j) = 2 * n - i := by omega
              rw [hsub] at hadd
              exact_mod_cast hadd.symm
    calc
      ∑ b ∈ range (2 * n + 1),
          (pathCount i 0 a : ℝ) * (pathCount (j - i) a b : ℝ) *
            (pathCount (2 * n - j) b 0 : ℝ)
        = (pathCount i 0 a : ℝ) * ∑ b ∈ range (2 * n + 1),
            (pathCount (j - i) a b : ℝ) * (pathCount (2 * n - j) b 0 : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            ring
      _ = (pathCount i 0 a : ℝ) * (pathCount (2 * n - i) a 0 : ℝ) := by rw [hsumB]
  rw [Finset.sum_congr rfl (fun a ha => hinner a ha)]
  -- outer a sum via pathCount_add
  have hadd := pathCount_add i (2 * n - i) 0 0
  have hsub : i + (2 * n - i) = 2 * n := by omega
  rw [hsub] at hadd
  have haddR : (pathCount (2 * n) 0 0 : ℝ) =
      ∑ a ∈ range (i + 1), (pathCount i 0 a : ℝ) * (pathCount (2 * n - i) a 0 : ℝ) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hadd
    push_cast at h
    rw [show 0 + i + 1 = i + 1 by omega] at h
    exact h
  exact haddR.symm

private lemma target_eq_momentSum (n i j m : ℕ) :
    (∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1),
        (pathCount i 0 a * pathCount (j - i) a b * pathCount (2 * n - j) b 0 : ℝ) *
          ((a : ℝ) - b) ^ (2 * m)) = momentSum n i j m := by
  rw [momentSum_eq_casts]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold momentTerm
  norm_num

/-- The even moments of the increment between the times `i` and `j` of a uniform nonnegative
excursion of length `2 n` are at most of the order of those of a random walk, uniformly in `n`,
`i` and `j`. -/
theorem exists_moment_excursion_increment_le (m : ℕ) :
    ∃ K : ℝ, ∀ n i j : ℕ, i ≤ j → j ≤ 2 * n →
      ∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1),
          (pathCount i 0 a * pathCount (j - i) a b * pathCount (2 * n - j) b 0 : ℝ) *
            ((a : ℝ) - b) ^ (2 * m) ≤
        K * ((j : ℝ) - i) ^ m * pathCount (2 * n) 0 0 := by
  by_cases hm0 : m = 0
  · subst m
    refine ⟨1, ?_⟩
    intro n i j hij hj
    rw [target_eq_momentSum, momentSum_zero hij hj]
    simp
  · have hm : 1 ≤ m := by omega
    refine ⟨(2 : ℝ) ^ (2 * m - 1) * (4 * momentBound m), ?_⟩
    intro n i j hij hj
    rw [target_eq_momentSum]
    by_cases hn0 : n = 0
    · subst n
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0
      subst hj0
      have h2m : 2 * m ≠ 0 := by omega
      have hmne : m ≠ 0 := by omega
      simp [momentSum, zero_pow h2m, zero_pow hmne]
    · have hn : 1 ≤ n := by omega
      have hpre := momentSum_first_half (n := n) (i := i) (j := j) (m := m)
      have hZ : 0 ≤ (pathCount (2 * n) 0 0 : ℝ) := by positivity
      have hKpos : 0 ≤ 4 * momentBound m := by
        have := momentBound_pos m
        positivity
      have hpowge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m - 1) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      by_cases hjn : j ≤ n
      · have hbound := momentSum_first_half (n := n) (i := i) (j := j) (m := m) hn hij hjn
        have hdiff_nonneg : 0 ≤ (j : ℝ) - (i : ℝ) := by
          have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
          linarith
        have hpow_nonneg : 0 ≤ ((j : ℝ) - (i : ℝ)) ^ m := pow_nonneg hdiff_nonneg m
        have hconst : 4 * momentBound m ≤
            (2 : ℝ) ^ (2 * m - 1) * (4 * momentBound m) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hconst (mul_nonneg hpow_nonneg hZ)
        calc
          momentSum n i j m ≤ 4 * momentBound m * ((j : ℝ) - (i : ℝ)) ^ m *
                (pathCount (2 * n) 0 0 : ℝ) := hbound
          _ = (4 * momentBound m) * (((j : ℝ) - (i : ℝ)) ^ m *
                (pathCount (2 * n) 0 0 : ℝ)) := by ring
          _ ≤ ((2 : ℝ) ^ (2 * m - 1) * (4 * momentBound m)) *
                (((j : ℝ) - (i : ℝ)) ^ m * (pathCount (2 * n) 0 0 : ℝ)) := hmul
          _ = (2 : ℝ) ^ (2 * m - 1) * (4 * momentBound m) *
                ((j : ℝ) - (i : ℝ)) ^ m * (pathCount (2 * n) 0 0 : ℝ) := by ring
      · have hjn' : n < j := by omega
        have hi2 : i ≤ 2 * n := by omega
        have hj2 : j ≤ 2 * n := by omega
        by_cases hni : n ≤ i
        · have hsym : momentSum n i j m = momentSum n (2 * n - j) (2 * n - i) m :=
            momentSum_symm hij hj
          have hbound := momentSum_first_half (n := n) (i := 2 * n - j) (j := 2 * n - i) (m := m)
            hn (by omega) (by omega)
          have hdiff : (((2 * n - i : ℕ) : ℝ) - ((2 * n - j : ℕ) : ℝ)) =
              (j : ℝ) - (i : ℝ) := by
            rw [Nat.cast_sub hi2, Nat.cast_sub hj2]
            push_cast
            ring
          rw [hdiff] at hbound
          have hdiff_nonneg : 0 ≤ (j : ℝ) - (i : ℝ) := by
            have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
            linarith
          have hpow_nonneg : 0 ≤ ((j : ℝ) - (i : ℝ)) ^ m := pow_nonneg hdiff_nonneg m
          have hconst : 4 * momentBound m ≤
              (2 : ℝ) ^ (2 * m - 1) * (4 * momentBound m) := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right hconst (mul_nonneg hpow_nonneg hZ)
          calc
            momentSum n i j m = momentSum n (2 * n - j) (2 * n - i) m := hsym
            _ ≤ 4 * momentBound m * ((j : ℝ) - (i : ℝ)) ^ m *
                  (pathCount (2 * n) 0 0 : ℝ) := hbound
            _ = (4 * momentBound m) * (((j : ℝ) - (i : ℝ)) ^ m *
                  (pathCount (2 * n) 0 0 : ℝ)) := by ring
            _ ≤ ((2 : ℝ) ^ (2 * m - 1) * (4 * momentBound m)) *
                  (((j : ℝ) - (i : ℝ)) ^ m * (pathCount (2 * n) 0 0 : ℝ)) := hmul
            _ = (2 : ℝ) ^ (2 * m - 1) * (4 * momentBound m) *
                  ((j : ℝ) - (i : ℝ)) ^ m * (pathCount (2 * n) 0 0 : ℝ) := by ring
        · have hin : i < n := by omega
          have hmid := momentSum_middle (n := n) (i := i) (j := j) (m := m) hin hjn' hj
          have hb1 := momentSum_first_half (n := n) (i := i) (j := n) (m := m)
            hn (by omega) (le_refl n)
          have hsym2 : momentSum n n j m = momentSum n (2 * n - j) n m := by
            simpa [show 2 * n - n = n by omega] using
              momentSum_symm (n := n) (i := n) (j := j) (m := m) (by omega) hj
          have hb2' := momentSum_first_half (n := n) (i := 2 * n - j) (j := n) (m := m)
            hn (by omega) (le_refl n)
          have hdiff2 : ((n : ℝ) - ((2 * n - j : ℕ) : ℝ)) = (j : ℝ) - (n : ℝ) := by
            rw [Nat.cast_sub hj2]
            push_cast
            ring
          rw [hdiff2] at hb2'
          have hb2 : momentSum n n j m ≤
              4 * momentBound m * ((j : ℝ) - (n : ℝ)) ^ m * (pathCount (2 * n) 0 0 : ℝ) := by
            rw [hsym2]
            exact hb2'
          have hni_nonneg : 0 ≤ (n : ℝ) - (i : ℝ) := by
            have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hin)
            linarith
          have hjn_nonneg : 0 ≤ (j : ℝ) - (n : ℝ) := by
            have : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_lt hjn')
            linarith
          have hsum_pows : ((n : ℝ) - (i : ℝ)) ^ m + ((j : ℝ) - (n : ℝ)) ^ m ≤
              ((j : ℝ) - (i : ℝ)) ^ m := by
            have hxy : (n : ℝ) - (i : ℝ) + ((j : ℝ) - (n : ℝ)) = (j : ℝ) - (i : ℝ) := by ring
            rw [← hxy]
            exact pow_add_pow_le hni_nonneg hjn_nonneg (by omega)
          have hmid_step := mul_le_mul_of_nonneg_left hsum_pows
            (by positivity : 0 ≤ (2 : ℝ) ^ (2 * m - 1) * (4 * momentBound m) *
              (pathCount (2 * n) 0 0 : ℝ))
          calc
            momentSum n i j m
              ≤ (2 : ℝ) ^ (2 * m - 1) * (momentSum n i n m + momentSum n n j m) := hmid
            _ ≤ (2 : ℝ) ^ (2 * m - 1) *
                  (4 * momentBound m * ((n : ℝ) - (i : ℝ)) ^ m * (pathCount (2 * n) 0 0 : ℝ) +
                    4 * momentBound m * ((j : ℝ) - (n : ℝ)) ^ m * (pathCount (2 * n) 0 0 : ℝ)) := by
                  gcongr
            _ = (2 : ℝ) ^ (2 * m - 1) * (4 * momentBound m) *
                  (((n : ℝ) - (i : ℝ)) ^ m + ((j : ℝ) - (n : ℝ)) ^ m) *
                  (pathCount (2 * n) 0 0 : ℝ) := by ring
            _ ≤ (2 : ℝ) ^ (2 * m - 1) * (4 * momentBound m) *
                  ((j : ℝ) - (i : ℝ)) ^ m * (pathCount (2 * n) 0 0 : ℝ) := by
                  have hmul := mul_le_mul_of_nonneg_left hsum_pows
                    (by positivity : 0 ≤ (2 : ℝ) ^ (2 * m - 1) * (4 * momentBound m) *
                      (pathCount (2 * n) 0 0 : ℝ))
                  nlinarith [hmul]

end BrownianMap

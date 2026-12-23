/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Lazy walks tracking Lipschitz profiles

This file proves that a lazy walk with uniform steps in `{-1, 0, 1}` follows any
Lipschitz profile at the diffusive scaling, with a uniform lower bound on the
number of good step sequences.
-/

@[expose] public section

open scoped Classical BigOperators NNReal

namespace BrownianMap

/-- The position at time `i` of the walk with steps `ε`. -/
def signWalk {N : ℕ} (ε : Fin N → SignType) (i : ℕ) : ℤ :=
  ∑ j : Fin N, if j.1 < i then (ε j : ℤ) else 0

private lemma signWalk_append_mid {m n : ℕ} (u : Fin m → SignType) (v : Fin n → SignType) (k : ℕ) :
    signWalk (Fin.append u v) (m + k) = signWalk u m + signWalk v k := by
  simp only [signWalk, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : (i : ℕ) < m + k := by omega
    rw [Fin.append_left]
    simp [Fin.castAdd, h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : m + (i : ℕ) < m + k ↔ (i : ℕ) < k := by omega
    rw [Fin.append_right]
    simp [Fin.natAdd, hiff]

private lemma signWalk_append_left {m n : ℕ} (u : Fin m → SignType) (v : Fin n → SignType) (j : ℕ)
    (hj : j ≤ m) : signWalk (Fin.append u v) j = signWalk u j := by
  simp only [signWalk, Fin.sum_univ_add]
  have h1 : (∑ i : Fin m, if ((Fin.castAdd n i : Fin (m + n)) : ℕ) < j then
      ((Fin.append u v (Fin.castAdd n i) : SignType) : ℤ) else 0) =
      ∑ i : Fin m, if (i : ℕ) < j then (u i : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.append_left]
    simp [Fin.castAdd]
  have h2 : (∑ i : Fin n, if ((Fin.natAdd m i : Fin (m + n)) : ℕ) < j then
      ((Fin.append u v (Fin.natAdd m i) : SignType) : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : ¬ m + (i : ℕ) < j := by omega
    rw [Fin.append_right]
    simp [Fin.natAdd, h]
  rw [h1, h2, add_zero]

private lemma signWalk_singleton (s : SignType) :
    signWalk (fun _ : Fin 1 => s) 1 = (s : ℤ) := by
  simp [signWalk]

private lemma card_signType : Fintype.card SignType = 3 := by
  rw [← Finset.card_univ, SignType.univ_eq]
  decide

private lemma sum_signType_val : (∑ s : SignType, (s : ℝ)) = 0 := by
  rw [SignType.univ_eq]; norm_num

private lemma sum_signType_sq : (∑ s : SignType, (s : ℝ)^2) = 2 := by
  rw [SignType.univ_eq]; norm_num

private lemma sum_signType_pow3 : (∑ s : SignType, (s : ℝ)^3) = 0 := by
  rw [SignType.univ_eq]; norm_num

private lemma sum_signType_pow4 : (∑ s : SignType, (s : ℝ)^4) = 2 := by
  rw [SignType.univ_eq]; norm_num

private lemma sum_signWalk_succ (m : ℕ) (F : ℤ → ℝ) :
    (∑ ε : Fin (m + 1) → SignType, F (signWalk ε (m + 1))) =
      ∑ ε' : Fin m → SignType, ∑ s : SignType, F (signWalk ε' m + (s : ℤ)) := by
  rw [← Fintype.sum_prod_type' (fun (ε' : Fin m → SignType) (s : SignType) =>
    F (signWalk ε' m + (s : ℤ)))]
  refine Fintype.sum_equiv (Fin.succFunEquiv SignType m) _ _ ?_
  intro ε
  generalize h : Fin.succFunEquiv SignType m ε = p
  obtain ⟨ε', s⟩ := p
  have hε : ε = (Fin.succFunEquiv SignType m).symm (ε', s) := by
    rw [← h]
    exact ((Fin.succFunEquiv SignType m).symm_apply_apply ε).symm
  rw [hε]
  change F (signWalk (Fin.append ε' (fun _ : Fin 1 => s)) (m + 1)) = F (signWalk ε' m + (s : ℤ))
  rw [signWalk_append_mid, signWalk_singleton]

private lemma sum_signWalk_linear (m : ℕ) :
    (∑ ε : Fin m → SignType, (signWalk ε m : ℝ)) = 0 := by
  induction m with
  | zero => simp [signWalk]
  | succ m ih =>
      rw [sum_signWalk_succ m (fun x : ℤ => (x : ℝ))]
      have hinner : ∀ ε' : Fin m → SignType,
          (∑ s : SignType, ((signWalk ε' m + (s : ℤ) : ℤ) : ℝ)) = 3 * (signWalk ε' m : ℝ) := by
        intro ε'
        push_cast
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_signType,
          sum_signType_val]
        simp [nsmul_eq_mul]
      simp_rw [hinner]
      rw [← Finset.mul_sum, ih, mul_zero]

private lemma sum_signWalk_sq (m : ℕ) :
    (∑ ε : Fin m → SignType, (signWalk ε m : ℝ)^2) = (2 * (m : ℝ) / 3) * (3 : ℝ)^m := by
  induction m with
  | zero => simp [signWalk]
  | succ m ih =>
      rw [sum_signWalk_succ m (fun x : ℤ => (x : ℝ)^2)]
      have hinner : ∀ ε' : Fin m → SignType,
          (∑ s : SignType, ((signWalk ε' m + (s : ℤ) : ℤ) : ℝ)^2) =
            3 * (signWalk ε' m : ℝ)^2 + 2 := by
        intro ε'
        push_cast
        have hsq : ∀ s : SignType,
            ((signWalk ε' m : ℝ) + (s : ℝ))^2 =
              (signWalk ε' m : ℝ)^2 + 2 * (signWalk ε' m : ℝ) * (s : ℝ) + (s : ℝ)^2 :=
          fun s => by ring
        simp_rw [hsq]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, card_signType, nsmul_eq_mul,
          ← Finset.mul_sum, sum_signType_val, sum_signType_sq]
        ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi_const, card_signType]
      simp only [nsmul_eq_mul]
      push_cast
      rw [pow_succ]
      ring

private lemma sum_signWalk_pow4_le (m : ℕ) :
    (∑ ε : Fin m → SignType, (signWalk ε m : ℝ)^4) ≤ (4 * (m : ℝ)^2 / 3) * (3 : ℝ)^m := by
  induction m with
  | zero => simp [signWalk]
  | succ m ih =>
      rw [sum_signWalk_succ m (fun x : ℤ => (x : ℝ)^4)]
      have hinner : ∀ ε' : Fin m → SignType,
          (∑ s : SignType, ((signWalk ε' m + (s : ℤ) : ℤ) : ℝ)^4) =
            3 * (signWalk ε' m : ℝ)^4 + 12 * (signWalk ε' m : ℝ)^2 + 2 := by
        intro ε'
        push_cast
        have h4 : ∀ s : SignType,
            ((signWalk ε' m : ℝ) + (s : ℝ))^4 =
              (signWalk ε' m : ℝ)^4 + 4 * (signWalk ε' m : ℝ)^3 * (s : ℝ) +
              6 * (signWalk ε' m : ℝ)^2 * (s : ℝ)^2 +
              4 * (signWalk ε' m : ℝ) * (s : ℝ)^3 + (s : ℝ)^4 := fun s => by ring
        simp_rw [h4]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, card_signType, nsmul_eq_mul,
          ← Finset.mul_sum, sum_signType_val, sum_signType_sq, sum_signType_pow3,
          sum_signType_pow4]
        ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_signWalk_sq, Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, card_signType]
      simp only [nsmul_eq_mul]
      push_cast
      have h4 : (3 : ℝ) ^ (m + 1) = 3 * 3^m := by rw [pow_succ]; ring
      rw [h4]
      have h3 : (0 : ℝ) ≤ 3 ^ m := by positivity
      calc
        3 * (∑ ε, (signWalk ε m : ℝ)^4) + 12 * (2 * (m : ℝ) / 3 * 3 ^ m) + 3 ^ m * 2
            ≤ 3 * ((4 * (m : ℝ)^2 / 3) * 3 ^ m) + 12 * (2 * (m : ℝ) / 3 * 3 ^ m) + 3 ^ m * 2 := by
              gcongr
        _ ≤ (4 * ((m : ℝ) + 1)^2 / 3) * (3 * 3 ^ m) := by
              nlinarith [h3]

private lemma paley_zygmund_card (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ.filter fun ε : Fin m → SignType =>
      (m : ℝ) / 3 ≤ (signWalk ε m : ℝ)^2).card : ℝ) ≥ (3 : ℝ)^m / 12 := by
  let P : (Fin m → SignType) → Prop := fun ε => (m : ℝ) / 3 ≤ (signWalk ε m : ℝ)^2
  let A := Finset.univ.filter P
  let S2 : (Fin m → SignType) → ℝ := fun ε => (signWalk ε m : ℝ)^2
  let S4 : (Fin m → SignType) → ℝ := fun ε => (signWalk ε m : ℝ)^4
  have hcard_univ : ((Finset.univ : Finset (Fin m → SignType)).card : ℝ) = (3 : ℝ)^m := by
    rw [Finset.card_univ, Fintype.card_pi_const, card_signType]
    push_cast
    rfl
  have hsum2 := sum_signWalk_sq m
  have hsum4 := sum_signWalk_pow4_le m
  -- lower bound on sum over A of S2
  have hsplit : (∑ ε ∈ A, S2 ε) + (∑ ε ∈ Finset.univ.filter (fun ε => ¬ P ε), S2 ε) =
      ∑ ε : Fin m → SignType, S2 ε := by
    simpa [A] using
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m → SignType)) P S2)
  have hcompl_le : (∑ ε ∈ Finset.univ.filter (fun ε => ¬ P ε), S2 ε) ≤
      ((m : ℝ) / 3) * ((Finset.univ.filter (fun ε => ¬ P ε)).card : ℝ) := by
    calc (∑ ε ∈ Finset.univ.filter (fun ε => ¬ P ε), S2 ε)
        ≤ ∑ _ε ∈ Finset.univ.filter (fun ε => ¬ P ε), ((m : ℝ) / 3) := by
          refine Finset.sum_le_sum fun ε hε => ?_
          rw [Finset.mem_filter] at hε
          have hlt : (signWalk ε m : ℝ)^2 < (m : ℝ) / 3 := lt_of_not_ge hε.2
          linarith
      _ = ((m : ℝ) / 3) * ((Finset.univ.filter (fun ε => ¬ P ε)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hcompl_card : ((Finset.univ.filter (fun ε => ¬ P ε)).card : ℝ) ≤ (3 : ℝ)^m := by
    rw [← hcard_univ]
    exact_mod_cast Finset.card_le_univ _
  have hAm : ((m : ℝ) / 3) * (3 : ℝ)^m ≤ ∑ ε ∈ A, S2 ε := by
    have h1 : (∑ ε ∈ Finset.univ.filter (fun ε => ¬ P ε), S2 ε) ≤ ((m : ℝ) / 3) * (3 : ℝ)^m :=
      le_trans hcompl_le (mul_le_mul_of_nonneg_left hcompl_card (by positivity))
    rw [hsum2] at hsplit
    linarith
  -- Cauchy-Schwarz on A
  have hcs : (∑ ε ∈ A, S2 ε)^2 ≤ (∑ ε ∈ A, S4 ε) * (A.card : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A S2 (fun _ => (1 : ℝ))
    have hS2 : ∀ ε, S2 ε ^ 2 = S4 ε := by
      intro ε
      simp only [S2, S4]
      ring
    simp_rw [hS2] at h
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hS4A : (∑ ε ∈ A, S4 ε) ≤ (4 * (m : ℝ)^2 / 3) * (3 : ℝ)^m := by
    refine le_trans ?_ hsum4
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro ε _ _
    positivity
  have hbound : ((m : ℝ) / 3 * (3 : ℝ)^m)^2 ≤ (4 * (m : ℝ)^2 / 3 * (3 : ℝ)^m) * (A.card : ℝ) := by
    calc ((m : ℝ) / 3 * (3 : ℝ)^m)^2
        ≤ (∑ ε ∈ A, S2 ε)^2 := by
          have h0 : (0 : ℝ) ≤ (m : ℝ) / 3 * (3 : ℝ)^m := by positivity
          gcongr
      _ ≤ (∑ ε ∈ A, S4 ε) * (A.card : ℝ) := hcs
      _ ≤ (4 * (m : ℝ)^2 / 3 * (3 : ℝ)^m) * (A.card : ℝ) := by gcongr
  have hp : (0 : ℝ) < (3 : ℝ)^m := by positivity
  have hmm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcard_nonneg : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have htarget : (3 : ℝ)^m / 12 * ((m : ℝ)^2 * (3 : ℝ)^m) ≤
      (A.card : ℝ) * ((m : ℝ)^2 * (3 : ℝ)^m) := by
    nlinarith [hbound, hcard_nonneg]
  exact le_of_mul_le_mul_right htarget (by positivity)

private def negWord {m : ℕ} (ε : Fin m → SignType) : Fin m → SignType :=
  fun j => -ε j

private lemma signWalk_negWord {m : ℕ} (ε : Fin m → SignType) (i : ℕ) :
    signWalk (negWord ε) i = - signWalk ε i := by
  simp only [signWalk, negWord, SignType.coe_neg]
  have h : ∀ j : Fin m, (if j.1 < i then (-(ε j : ℤ)) else 0) =
      -(if j.1 < i then (ε j : ℤ) else 0) := by
    intro j; split_ifs <;> simp
  simp_rw [h, Finset.sum_neg_distrib]

private lemma negWord_injective {m : ℕ} : Function.Injective (negWord (m := m)) := by
  intro ε₁ ε₂ h
  funext j
  have := congrFun h j
  simp only [negWord] at this
  exact neg_inj.mp this

private lemma card_sqrt_ge (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ.filter fun ε : Fin m → SignType =>
      Real.sqrt ((m : ℝ) / 3) ≤ (signWalk ε m : ℝ)).card : ℝ) ≥ (3 : ℝ)^m / 24 := by
  let r : ℝ := Real.sqrt ((m : ℝ) / 3)
  let Bp := Finset.univ.filter fun ε : Fin m → SignType => r ≤ (signWalk ε m : ℝ)
  let Bm := Finset.univ.filter fun ε : Fin m → SignType => (signWalk ε m : ℝ) ≤ -r
  let A := Finset.univ.filter fun ε : Fin m → SignType => (m : ℝ) / 3 ≤ (signWalk ε m : ℝ)^2
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = (m : ℝ) / 3 := Real.sq_sqrt (by positivity)
  have hA : (3 : ℝ)^m / 12 ≤ (A.card : ℝ) := by
    simpa [A] using paley_zygmund_card m hm
  have hcard_eq : Bp.card = Bm.card := by
    refine Finset.card_bij (fun ε _ => negWord ε) ?_ ?_ ?_
    · intro ε hε
      simp only [Bp, Bm, Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
      rw [signWalk_negWord]
      push_cast
      linarith
    · intro ε₁ _ ε₂ _ h
      exact negWord_injective h
    · intro b hb
      simp only [Bm, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨negWord b, ?_, ?_⟩
      · simp only [Bp, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [signWalk_negWord]
        push_cast
        linarith
      · funext j
        simp [negWord]
  have hsub : A ⊆ Bp ∪ Bm := by
    intro ε hε
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hε
    have hsq : r^2 ≤ (signWalk ε m : ℝ)^2 := by
      rw [hr2]; exact hε
    have hcases : r ≤ (signWalk ε m : ℝ) ∨ (signWalk ε m : ℝ) ≤ -r := by
      by_contra hc
      rw [not_or] at hc
      have hSlt : (signWalk ε m : ℝ) < r := lt_of_not_ge hc.1
      have hSgt : -r < (signWalk ε m : ℝ) := lt_of_not_ge hc.2
      have hpos : 0 < (r - (signWalk ε m : ℝ)) * ((signWalk ε m : ℝ) + r) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [hpos, hsq]
    simp only [Finset.mem_union, Bp, Bm, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcases
  have hle : A.card ≤ Bp.card + Bm.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le Bp Bm)
  rw [← hcard_eq] at hle
  have hleR : (A.card : ℝ) ≤ (Bp.card : ℝ) + (Bp.card : ℝ) := by
    exact_mod_cast hle
  have hfin : (3 : ℝ)^m / 24 ≤ (Bp.card : ℝ) := by
    nlinarith [hA, hleR]
  simpa [Bp, r] using hfin

private lemma signWalk_finCongr {m n : ℕ} (h : m = n) (f : Fin n → SignType) (k : ℕ) :
    signWalk (f ∘ finCongr h) k = signWalk f k := by
  subst h
  simp

private def splitEquiv {m i : ℕ} (hi : i ≤ m) :
    (Fin m → SignType) ≃ (Fin i → SignType) × (Fin (m - i) → SignType) :=
  (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hi).symm) (Equiv.refl SignType)).trans
    (Fin.appendEquiv i (m - i)).symm

private lemma append_splitEquiv' {m i : ℕ} (hi : i ≤ m) (w : Fin m → SignType) :
    Fin.append (splitEquiv hi w).1 (splitEquiv hi w).2 =
      w ∘ (finCongr (Nat.add_sub_of_le hi).symm).symm := by
  have hfun : splitEquiv hi w = (Fin.appendEquiv i (m - i)).symm
      (w ∘ (finCongr (Nat.add_sub_of_le hi).symm).symm) := by
    simp [splitEquiv, Equiv.arrowCongr]
  rw [hfun]
  simpa [Fin.appendEquiv] using (Fin.appendEquiv i (m - i)).apply_symm_apply
    (w ∘ (finCongr (Nat.add_sub_of_le hi).symm).symm)

private lemma append_splitEquiv {m i : ℕ} (hi : i ≤ m) (w : Fin m → SignType) :
    (Fin.append (splitEquiv hi w).1 (splitEquiv hi w).2) ∘
      finCongr (Nat.add_sub_of_le hi).symm = w := by
  rw [append_splitEquiv' hi w]
  ext k
  simp

private lemma signWalk_prefix {m i : ℕ} (hi : i ≤ m) (w : Fin m → SignType) (j : ℕ) (hj : j ≤ i) :
    signWalk w j = signWalk (splitEquiv hi w).1 j := by
  generalize hu : (splitEquiv hi w).1 = u
  generalize hv : (splitEquiv hi w).2 = v
  have hw : w = (Fin.append u v) ∘ finCongr (Nat.add_sub_of_le hi).symm := by
    have := append_splitEquiv hi w
    rw [hu, hv] at this
    exact this.symm
  rw [hw, signWalk_finCongr, signWalk_append_left _ _ j hj]

private lemma signWalk_congr_index {N : ℕ} (f : Fin N → SignType) {k l : ℕ} (hkl : k = l) :
    signWalk f k = signWalk f l := by
  rw [hkl]

private lemma signWalk_split_total {m i : ℕ} (hi : i ≤ m) (w : Fin m → SignType) :
    signWalk w m = signWalk (splitEquiv hi w).1 i + signWalk (splitEquiv hi w).2 (m - i) := by
  generalize hu : (splitEquiv hi w).1 = u
  generalize hv : (splitEquiv hi w).2 = v
  have hw : w = (Fin.append u v) ∘ finCongr (Nat.add_sub_of_le hi).symm := by
    have := append_splitEquiv hi w
    rw [hu, hv] at this
    exact this.symm
  rw [hw, signWalk_finCongr]
  rw [← signWalk_congr_index (Fin.append u v) (Nat.add_sub_of_le hi)]
  exact signWalk_append_mid u v (m - i)

private lemma card_eq_sum_ite {n : ℕ} (P : (Fin n → SignType) → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℝ) =
      ∑ w : Fin n → SignType, if P w then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

private def hitAt {m : ℕ} (L : ℝ) (i : ℕ) (w : Fin m → SignType) : Prop :=
  (∀ j < i, |(signWalk w j : ℝ)| < L) ∧ L ≤ |(signWalk w i : ℝ)|

private lemma hitAt_iff_of_prefix {m i : ℕ} (hi : i ≤ m) (L : ℝ) (w : Fin m → SignType) :
    hitAt L i w ↔ hitAt L i (splitEquiv hi w).1 := by
  constructor <;> intro h
  · refine ⟨fun j hj => ?_, ?_⟩
    · have := h.1 j hj
      rwa [signWalk_prefix hi w j (Nat.le_of_lt hj)] at this
    · have := h.2
      rwa [signWalk_prefix hi w i le_rfl] at this
  · refine ⟨fun j hj => ?_, ?_⟩
    · have := h.1 j hj
      rw [signWalk_prefix hi w j (Nat.le_of_lt hj)]
      exact this
    · have := h.2
      rw [signWalk_prefix hi w i le_rfl]
      exact this

private lemma hitAt_card_mul_three_pow {m i : ℕ} (hi : i ≤ m) (L : ℝ) :
    ((Finset.univ.filter fun w : Fin m → SignType => hitAt L i w).card : ℝ) =
      (3 : ℝ) ^ (m - i) *
        ((Finset.univ.filter fun u : Fin i → SignType => hitAt L i u).card : ℝ) := by
  have hsum : (∑ w : Fin m → SignType, if hitAt L i w then (1 : ℝ) else 0) =
      ∑ u : Fin i → SignType, ∑ v : Fin (m - i) → SignType,
        if hitAt L i u then (1 : ℝ) else 0 := by
    rw [← Equiv.sum_comp (splitEquiv hi).symm
      (fun w : Fin m → SignType => if hitAt L i w then (1 : ℝ) else 0)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    set w := (splitEquiv hi).symm (u, v)
    have hw : (splitEquiv hi w).1 = u := by simp [w]
    have hiff : hitAt L i w ↔ hitAt L i u := by
      rw [hitAt_iff_of_prefix hi L w, hw]
    simp only [hiff]
  rw [card_eq_sum_ite (fun w : Fin m → SignType => hitAt L i w)] at *
  rw [hsum, card_eq_sum_ite (fun u : Fin i → SignType => hitAt L i u)]
  have hinner : ∀ u : Fin i → SignType,
      (∑ v : Fin (m - i) → SignType, if hitAt L i u then (1 : ℝ) else 0) =
        (3 : ℝ)^(m - i) * (if hitAt L i u then (1 : ℝ) else 0) := by
    intro u
    by_cases hu : hitAt L i u
    · simp only [hu, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_pi_const,
        card_signType]
      simp [nsmul_eq_mul]
    · simp [hu]
  simp_rw [hinner, ← Finset.mul_sum]

private lemma hitAt_sum_sq_ge {m i : ℕ} (hi : i ≤ m) (L : ℝ) (hL : 0 ≤ L) :
    L^2 * ((Finset.univ.filter fun w : Fin m → SignType => hitAt L i w).card : ℝ) ≤
      ∑ w ∈ Finset.univ.filter (fun w : Fin m → SignType => hitAt L i w),
        (signWalk w m : ℝ)^2 := by
  let A := Finset.univ.filter fun w : Fin m → SignType => hitAt L i w
  let B := Finset.univ.filter fun u : Fin i → SignType => hitAt L i u
  have hsum : (∑ w ∈ A, (signWalk w m : ℝ)^2) =
      ∑ u : Fin i → SignType, ∑ v : Fin (m - i) → SignType,
        if hitAt L i u then
          ((signWalk u i : ℝ) + (signWalk v (m - i) : ℝ))^2 else 0 := by
    rw [Finset.sum_filter]
    rw [← Equiv.sum_comp (splitEquiv hi).symm
      (fun w : Fin m → SignType => if hitAt L i w then (signWalk w m : ℝ)^2 else 0)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    set w := (splitEquiv hi).symm (u, v)
    have hw1 : (splitEquiv hi w).1 = u := by simp [w]
    have hw2 : (splitEquiv hi w).2 = v := by simp [w]
    have hwT : signWalk w m = signWalk u i + signWalk v (m - i) := by
      rw [signWalk_split_total hi w, hw1, hw2]
    have hiff : hitAt L i w ↔ hitAt L i u := by
      rw [hitAt_iff_of_prefix hi L w, hw1]
    rw [hwT, hiff]
    push_cast
    rfl
  have hinner : ∀ u : Fin i → SignType,
      (∑ v : Fin (m - i) → SignType,
        if hitAt L i u then
          ((signWalk u i : ℝ) + (signWalk v (m - i) : ℝ))^2 else 0)
      = if hitAt L i u then
          ∑ v : Fin (m - i) → SignType,
            ((signWalk u i : ℝ) + (signWalk v (m - i) : ℝ))^2
        else 0 := by
    intro u
    by_cases hu : hitAt L i u <;> simp [hu]
  have hlow : ∀ u : Fin i → SignType, hitAt L i u →
      (3 : ℝ)^(m - i) * L^2 ≤
        ∑ v : Fin (m - i) → SignType,
          ((signWalk u i : ℝ) + (signWalk v (m - i) : ℝ))^2 := by
    intro u hu
    have habs : L ≤ |(signWalk u i : ℝ)| := hu.2
    have hsq : L^2 ≤ (signWalk u i : ℝ)^2 := by
      nlinarith [hL, abs_nonneg (signWalk u i : ℝ), sq_abs (signWalk u i : ℝ)]
    have hformula : (∑ v : Fin (m - i) → SignType,
        ((signWalk u i : ℝ) + (signWalk v (m - i) : ℝ))^2) =
        (3 : ℝ)^(m - i) * (signWalk u i : ℝ)^2 +
          2 * (signWalk u i : ℝ) * 0 +
          (2 * ((m - i : ℕ) : ℝ) / 3) * (3 : ℝ)^(m - i) := by
      have hsqv : ∀ v : Fin (m - i) → SignType,
          ((signWalk u i : ℝ) + (signWalk v (m - i) : ℝ))^2 =
            (signWalk u i : ℝ)^2 + 2 * (signWalk u i : ℝ) * (signWalk v (m - i) : ℝ) +
              (signWalk v (m - i) : ℝ)^2 := fun v => by ring
      simp_rw [hsqv]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi_const, card_signType, ← Finset.mul_sum, sum_signWalk_linear (m - i),
        sum_signWalk_sq (m - i)]
      simp [nsmul_eq_mul]
    have hnonneg : 0 ≤ (2 * ((m - i : ℕ) : ℝ) / 3) * (3 : ℝ)^(m - i) := by positivity
    have hp : 0 ≤ (3 : ℝ)^(m - i) := by positivity
    calc (3 : ℝ)^(m - i) * L^2
        ≤ (3 : ℝ)^(m - i) * (signWalk u i : ℝ)^2 := by gcongr
      _ ≤ (3 : ℝ)^(m - i) * (signWalk u i : ℝ)^2 + 2 * (signWalk u i : ℝ) * 0 +
            (2 * ((m - i : ℕ) : ℝ) / 3) * (3 : ℝ)^(m - i) := by linarith
      _ = ∑ v : Fin (m - i) → SignType,
            ((signWalk u i : ℝ) + (signWalk v (m - i) : ℝ))^2 := hformula.symm
  rw [hsum]
  simp_rw [hinner]
  calc L^2 * (A.card : ℝ)
      = ((3 : ℝ)^(m - i) * L^2) * (B.card : ℝ) := by
          have hcard := hitAt_card_mul_three_pow hi L
          change L^2 * (A.card : ℝ) = (3 : ℝ)^(m - i) * L^2 * (B.card : ℝ)
          rw [show (A.card : ℝ) = (3 : ℝ)^(m - i) * (B.card : ℝ) from hcard]
          ring
    _ = ∑ u : Fin i → SignType, if hitAt L i u then (3 : ℝ)^(m - i) * L^2 else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ ∑ u : Fin i → SignType, if hitAt L i u then
          ∑ v : Fin (m - i) → SignType,
            ((signWalk u i : ℝ) + (signWalk v (m - i) : ℝ))^2 else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hu : hitAt L i u
          · simp only [hu, ite_true]
            exact hlow u hu
          · simp [hu]

private lemma card_hit_le (m : ℕ) (L : ℝ) (hL : 0 < L) :
    ((Finset.univ.filter fun w : Fin m → SignType =>
      ∃ i ≤ m, L ≤ |(signWalk w i : ℝ)|).card : ℝ) ≤
      (2 * (m : ℝ) / (3 * L^2)) * (3 : ℝ)^m := by
  let Hset := Finset.univ.filter fun w : Fin m → SignType =>
    ∃ i ≤ m, L ≤ |(signWalk w i : ℝ)|
  let H : ℕ → Finset (Fin m → SignType) := fun i => Finset.univ.filter fun w => hitAt L i w
  have hpairwise : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint H := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    change Disjoint (H i) (H j)
    rw [Finset.disjoint_left]
    intro w hwi hwj
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := hwj.1 i hlt
      linarith [hwi.2]
    · have := hwi.1 j hgt
      linarith [hwj.2]
  have hHset : Hset = Finset.biUnion (Finset.range (m + 1)) H := by
    ext w
    simp only [Hset, H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, hle⟩
      let P : ℕ → Prop := fun k => k ≤ m ∧ L ≤ |(signWalk w k : ℝ)|
      have hex : ∃ k, P k := ⟨i, hi, hle⟩
      let k0 := Nat.find hex
      have hk0 : P k0 := Nat.find_spec hex
      have hmin : ∀ j < k0, ¬ P j := fun j hj => Nat.find_min hex hj
      refine ⟨k0, Nat.lt_succ_of_le hk0.1, ?_⟩
      refine ⟨fun j hj => ?_, hk0.2⟩
      exact lt_of_not_ge fun hge =>
        hmin j hj ⟨Nat.le_of_lt (lt_of_lt_of_le hj hk0.1), hge⟩
    · rintro ⟨i, hi, hwi⟩
      exact ⟨i, Nat.le_of_lt_succ hi, hwi.2⟩
  have hcard : (Hset.card : ℝ) = ∑ i ∈ Finset.range (m + 1), ((H i).card : ℝ) := by
    rw [hHset, Finset.card_biUnion hpairwise]
    push_cast
    rfl
  have hsum_biUnion : (∑ w ∈ Hset, (signWalk w m : ℝ)^2) =
      ∑ i ∈ Finset.range (m + 1), ∑ w ∈ H i, (signWalk w m : ℝ)^2 := by
    rw [hHset]
    exact Finset.sum_biUnion hpairwise
  have hlow : L^2 * (Hset.card : ℝ) ≤ ∑ w ∈ Hset, (signWalk w m : ℝ)^2 := by
    rw [hcard, hsum_biUnion, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have := hitAt_sum_sq_ge him L hL.le
    simpa [H] using this
  have hup : ∑ w ∈ Hset, (signWalk w m : ℝ)^2 ≤ (2 * (m : ℝ) / 3) * (3 : ℝ)^m := by
    calc ∑ w ∈ Hset, (signWalk w m : ℝ)^2
        ≤ ∑ w : Fin m → SignType, (signWalk w m : ℝ)^2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro w _ _
          positivity
      _ = (2 * (m : ℝ) / 3) * (3 : ℝ)^m := sum_signWalk_sq m
  have hL2 : (0 : ℝ) < L^2 := by positivity
  have hmain : L^2 * (Hset.card : ℝ) ≤ (2 * (m : ℝ) / 3) * (3 : ℝ)^m := hlow.trans hup
  have h1 : (Hset.card : ℝ) ≤ ((2 * (m : ℝ) / 3) * (3 : ℝ)^m) / L^2 := by
    rw [le_div_iff₀ hL2]
    simpa [mul_comm] using hmain
  have h2 : ((2 * (m : ℝ) / 3) * (3 : ℝ)^m) / L^2 =
      (2 * (m : ℝ) / (3 * L^2)) * (3 : ℝ)^m := by
    field_simp
  rwa [h2] at h1

private lemma card_sqrt_le_ge (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ.filter fun ε : Fin m → SignType =>
      (signWalk ε m : ℝ) ≤ -Real.sqrt ((m : ℝ) / 3)).card : ℝ) ≥ (3 : ℝ)^m / 24 := by
  let Bp := Finset.univ.filter fun ε : Fin m → SignType =>
    Real.sqrt ((m : ℝ) / 3) ≤ (signWalk ε m : ℝ)
  let Bm := Finset.univ.filter fun ε : Fin m → SignType =>
    (signWalk ε m : ℝ) ≤ -Real.sqrt ((m : ℝ) / 3)
  have hcard : Bm.card = Bp.card := by
    refine Finset.card_bij (fun ε _ => negWord ε) ?_ ?_ ?_
    · intro ε hε
      simp only [Bm, Bp, Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
      rw [signWalk_negWord]
      push_cast
      linarith
    · exact fun _ _ _ _ h => negWord_injective h
    · intro b hb
      simp only [Bp, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨negWord b, ?_, ?_⟩
      · simp only [Bm, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [signWalk_negWord]
        push_cast
        linarith
      · funext j; simp [negWord, neg_neg]
  have hBp : (3 : ℝ)^m / 24 ≤ (Bp.card : ℝ) := by
    simpa [Bp] using card_sqrt_ge m hm
  rw [hcard]
  exact hBp

private lemma card_Eplus_ge (m : ℕ) (hm : 1 ≤ m) (L μ : ℝ)
    (hL : 0 < L) (hμ : μ ≤ Real.sqrt ((m : ℝ) / 3))
    (hmax : 2 * (m : ℝ) / (3 * L^2) ≤ 1 / 48) :
    ((Finset.univ.filter fun w : Fin m → SignType =>
      μ ≤ (signWalk w m : ℝ) ∧ ∀ i ≤ m, |(signWalk w i : ℝ)| ≤ L).card : ℝ) ≥
      (3 : ℝ)^m / 48 := by
  let E := Finset.univ.filter fun w : Fin m → SignType =>
    μ ≤ (signWalk w m : ℝ) ∧ ∀ i ≤ m, |(signWalk w i : ℝ)| ≤ L
  let Bp := Finset.univ.filter fun w : Fin m → SignType =>
    Real.sqrt ((m : ℝ) / 3) ≤ (signWalk w m : ℝ)
  let Bad := Finset.univ.filter fun w : Fin m → SignType =>
    ∃ i ≤ m, L ≤ |(signWalk w i : ℝ)|
  have hsub : Bp \ Bad ⊆ E := by
    intro w hw
    simp only [Finset.mem_sdiff, Bp, Bad, E, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    constructor
    · exact le_trans hμ hw.1
    · intro i hi
      by_contra h
      exact hw.2 ⟨i, hi, le_of_lt (lt_of_not_ge h)⟩
  have hBp : (3 : ℝ)^m / 24 ≤ (Bp.card : ℝ) := by
    simpa [Bp] using card_sqrt_ge m hm
  have hBad : (Bad.card : ℝ) ≤ (3 : ℝ)^m / 48 := by
    have h1 : (Bad.card : ℝ) ≤ (2 * (m : ℝ) / (3 * L^2)) * (3 : ℝ)^m := by
      simpa [Bad] using card_hit_le m L hL
    have h3 : (0 : ℝ) ≤ (3 : ℝ)^m := by positivity
    nlinarith [h1, hmax, h3]
  have h3pos : (0 : ℝ) < (3 : ℝ)^m := by positivity
  have hBad_lt_Bp : Bad.card < Bp.card := by
    have : (Bad.card : ℝ) < (Bp.card : ℝ) := by linarith
    exact_mod_cast this
  have hcard_sub : ((Bp.card - Bad.card : ℕ) : ℝ) ≤ (E.card : ℝ) := by
    have hnat : Bp.card - Bad.card ≤ (Bp \ Bad).card := Finset.le_card_sdiff Bad Bp
    have hcard_le : (Bp \ Bad).card ≤ E.card := Finset.card_le_card hsub
    exact_mod_cast le_trans hnat hcard_le
  have hnum : (3 : ℝ)^m / 48 ≤ ((Bp.card - Bad.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hBad_lt_Bp)]
    linarith
  linarith

private lemma card_Eminus_ge (m : ℕ) (hm : 1 ≤ m) (L μ : ℝ)
    (hL : 0 < L) (hμ : μ ≤ Real.sqrt ((m : ℝ) / 3))
    (hmax : 2 * (m : ℝ) / (3 * L^2) ≤ 1 / 48) :
    ((Finset.univ.filter fun w : Fin m → SignType =>
      (signWalk w m : ℝ) ≤ -μ ∧ ∀ i ≤ m, |(signWalk w i : ℝ)| ≤ L).card : ℝ) ≥
      (3 : ℝ)^m / 48 := by
  let E := Finset.univ.filter fun w : Fin m → SignType =>
    (signWalk w m : ℝ) ≤ -μ ∧ ∀ i ≤ m, |(signWalk w i : ℝ)| ≤ L
  let Bm := Finset.univ.filter fun w : Fin m → SignType =>
    (signWalk w m : ℝ) ≤ -Real.sqrt ((m : ℝ) / 3)
  let Bad := Finset.univ.filter fun w : Fin m → SignType =>
    ∃ i ≤ m, L ≤ |(signWalk w i : ℝ)|
  have hsub : Bm \ Bad ⊆ E := by
    intro w hw
    simp only [Finset.mem_sdiff, Bm, Bad, E, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    constructor
    · exact le_trans hw.1 (neg_le_neg hμ)
    · intro i hi
      by_contra h
      exact hw.2 ⟨i, hi, le_of_lt (lt_of_not_ge h)⟩
  have hBm : (3 : ℝ)^m / 24 ≤ (Bm.card : ℝ) := by
    simpa [Bm] using card_sqrt_le_ge m hm
  have hBad : (Bad.card : ℝ) ≤ (3 : ℝ)^m / 48 := by
    have h1 : (Bad.card : ℝ) ≤ (2 * (m : ℝ) / (3 * L^2)) * (3 : ℝ)^m := by
      simpa [Bad] using card_hit_le m L hL
    have h3 : (0 : ℝ) ≤ (3 : ℝ)^m := by positivity
    nlinarith [h1, hmax, h3]
  have h3pos : (0 : ℝ) < (3 : ℝ)^m := by positivity
  have hBad_lt_Bm : Bad.card < Bm.card := by
    have : (Bad.card : ℝ) < (Bm.card : ℝ) := by linarith
    exact_mod_cast this
  have hcard_sub : ((Bm.card - Bad.card : ℕ) : ℝ) ≤ (E.card : ℝ) := by
    have hnat : Bm.card - Bad.card ≤ (Bm \ Bad).card := Finset.le_card_sdiff Bad Bm
    have hcard_le : (Bm \ Bad).card ≤ E.card := Finset.card_le_card hsub
    exact_mod_cast le_trans hnat hcard_le
  have hnum : (3 : ℝ)^m / 48 ≤ ((Bm.card - Bad.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hBad_lt_Bm)]
    linarith
  linarith

private def BlockEv (m : ℕ) (p : ℕ → ℝ) (δR D' : ℝ) (t : ℕ) (w : Fin m → SignType) : Prop :=
  |D' + (signWalk w m : ℝ) - (p (t + m) - p t)| ≤ δR / 2 ∧
  ∀ i ≤ m, |D' + (signWalk w i : ℝ) - (p (t + i) - p t)| ≤ δR

private lemma card_blockEvent_ge (m : ℕ) (hm : 1 ≤ m) (δR μ : ℝ)
    (hδR : 0 < δR) (hμL : μ ≤ δR / 4)
    (hμsqrt : μ ≤ Real.sqrt ((m : ℝ) / 3))
    (hmax : 2 * (m : ℝ) / (3 * (δR / 4)^2) ≤ 1 / 48)
    (D' : ℝ) (hD' : |D'| ≤ δR / 2) (p : ℕ → ℝ) (t : ℕ)
    (hp : ∀ i ≤ m, |p (t + i) - p t| ≤ μ) :
    ((Finset.univ.filter fun w : Fin m → SignType =>
      |D' + (signWalk w m : ℝ) - (p (t + m) - p t)| ≤ δR / 2 ∧
      ∀ i ≤ m, |D' + (signWalk w i : ℝ) - (p (t + i) - p t)| ≤ δR).card : ℝ) ≥ (3 : ℝ)^m / 48 := by
  let E := Finset.univ.filter fun w : Fin m → SignType =>
      |D' + (signWalk w m : ℝ) - (p (t + m) - p t)| ≤ δR / 2 ∧
      ∀ i ≤ m, |D' + (signWalk w i : ℝ) - (p (t + i) - p t)| ≤ δR
  let Ep := Finset.univ.filter fun w : Fin m → SignType =>
      μ ≤ (signWalk w m : ℝ) ∧ ∀ i ≤ m, |(signWalk w i : ℝ)| ≤ δR / 4
  let Em := Finset.univ.filter fun w : Fin m → SignType =>
      (signWalk w m : ℝ) ≤ -μ ∧ ∀ i ≤ m, |(signWalk w i : ℝ)| ≤ δR / 4
  have h4pos : (0 : ℝ) < δR / 4 := by positivity
  have hEp : (3 : ℝ)^m / 48 ≤ (Ep.card : ℝ) := by
    simpa [Ep] using card_Eplus_ge m hm (δR / 4) μ h4pos hμsqrt hmax
  have hEm : (3 : ℝ)^m / 48 ≤ (Em.card : ℝ) := by
    simpa [Em] using card_Eminus_ge m hm (δR / 4) μ h4pos hμsqrt hmax
  have hDte : D' ≤ δR / 2 := (abs_le.mp hD').2
  have hDge : -(δR / 2) ≤ D' := (abs_le.mp hD').1
  have hΔ : ∀ i ≤ m, |p (t + i) - p t| ≤ δR / 4 := fun i hi => le_trans (hp i hi) hμL
  have htri : ∀ (w : Fin m → SignType) (i : ℕ), i ≤ m →
      |D' + (signWalk w i : ℝ) - (p (t + i) - p t)| ≤
        |D'| + |(signWalk w i : ℝ)| + |p (t + i) - p t| := by
    intro w i hi
    calc |D' + (signWalk w i : ℝ) - (p (t + i) - p t)|
        = |D' + ((signWalk w i : ℝ) - (p (t + i) - p t))| := by ring_nf
      _ ≤ |D'| + |(signWalk w i : ℝ) - (p (t + i) - p t)| := abs_add_le _ _
      _ ≤ |D'| + (|(signWalk w i : ℝ)| + |p (t + i) - p t|) := by
          have := abs_sub (signWalk w i : ℝ) (p (t + i) - p t)
          linarith
      _ = |D'| + |(signWalk w i : ℝ)| + |p (t + i) - p t| := by ring
  have hsub_pos : D' < 0 → Ep ⊆ E := by
    intro hDneg w hw
    simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with ⟨hSm, hmaxw⟩
    have hDle : D' ≤ 0 := le_of_lt hDneg
    constructor
    · have hΔm := hΔ m le_rfl
      have hpm := hp m le_rfl
      have hSmL : (signWalk w m : ℝ) ≤ δR / 4 := (abs_le.mp (hmaxw m le_rfl)).2
      have hlow : -(δR / 2) ≤ D' + (signWalk w m : ℝ) - (p (t + m) - p t) := by
        have h1 := (abs_le.mp hpm).2
        linarith
      have hup : D' + (signWalk w m : ℝ) - (p (t + m) - p t) ≤ δR / 2 := by
        have h1 := (abs_le.mp hΔm).1
        linarith
      exact abs_le.mpr ⟨hlow, hup⟩
    · intro i hi
      have hSi : |(signWalk w i : ℝ)| ≤ δR / 4 := hmaxw i hi
      have hΔi : |p (t + i) - p t| ≤ δR / 4 := hΔ i hi
      have h := htri w i hi
      linarith
  have hsub_neg : 0 ≤ D' → Em ⊆ E := by
    intro hDpos w hw
    simp only [Em, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with ⟨hSm, hmaxw⟩
    constructor
    · have hΔm := hΔ m le_rfl
      have hpm := hp m le_rfl
      have hSmL : -(δR / 4) ≤ (signWalk w m : ℝ) := (abs_le.mp (hmaxw m le_rfl)).1
      have hlow : -(δR / 2) ≤ D' + (signWalk w m : ℝ) - (p (t + m) - p t) := by
        have h1 := (abs_le.mp hpm).2
        linarith
      have hup : D' + (signWalk w m : ℝ) - (p (t + m) - p t) ≤ δR / 2 := by
        have h1 := (abs_le.mp hpm).1
        linarith
      exact abs_le.mpr ⟨hlow, hup⟩
    · intro i hi
      have hSi : |(signWalk w i : ℝ)| ≤ δR / 4 := hmaxw i hi
      have hΔi : |p (t + i) - p t| ≤ δR / 4 := hΔ i hi
      have h := htri w i hi
      linarith
  have hcard : (3 : ℝ)^m / 48 ≤ (E.card : ℝ) := by
    rcases lt_or_ge D' 0 with hneg | hpos
    · exact le_trans hEp (by exact_mod_cast Finset.card_le_card (hsub_pos hneg))
    · exact le_trans hEm (by exact_mod_cast Finset.card_le_card (hsub_neg hpos))
  simpa [E] using hcard

private lemma signWalk_zero {N : ℕ} (ε : Fin N → SignType) : signWalk ε 0 = 0 := by
  simp [signWalk]

private def Good (m k : ℕ) (p : ℕ → ℝ) (δR D : ℝ) (ω : Fin (m * k) → SignType) : Prop :=
  (∀ b ≤ k, |D + (signWalk ω (m * b) : ℝ) - (p (m * b) - p 0)| ≤ δR / 2) ∧
  (∀ i ≤ m * k, |D + (signWalk ω i : ℝ) - (p i - p 0)| ≤ δR)

private lemma filter_BlockEv (m : ℕ) (p : ℕ → ℝ) (δR D' : ℝ) (t : ℕ) :
    (Finset.univ.filter fun w : Fin m → SignType => BlockEv m p δR D' t w) =
      Finset.univ.filter fun w : Fin m → SignType =>
        |D' + (signWalk w m : ℝ) - (p (t + m) - p t)| ≤ δR / 2 ∧
        ∀ i ≤ m, |D' + (signWalk w i : ℝ) - (p (t + i) - p t)| ≤ δR := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private lemma card_steer_aux (m : ℕ) (δR : ℝ) (hδR : 0 < δR)
    (p : ℕ → ℝ)
    (hblock : ∀ (D' : ℝ), |D'| ≤ δR / 2 → ∀ t : ℕ,
      ((Finset.univ.filter fun w : Fin m → SignType => BlockEv m p δR D' t w).card : ℝ) ≥
        (3 : ℝ)^m / 48)
    (k : ℕ) (D : ℝ) (hD : |D| ≤ δR / 2) :
    ((Finset.univ.filter fun ω : Fin (m * k) → SignType => Good m k p δR D ω).card : ℝ) ≥
      (1 / 48 : ℝ)^k * (3 : ℝ)^(m * k) := by
  induction k generalizing D with
  | zero =>
      have hfilter : (Finset.univ.filter fun ω : Fin (m * 0) → SignType => Good m 0 p δR D ω) =
          Finset.univ := by
        refine Finset.filter_true_of_mem ?_
        intro ω _
        constructor
        · intro b hb
          have hb0 : b = 0 := Nat.le_zero.mp hb
          subst hb0
          simp [signWalk, hD]
        · intro i hi
          have hi0 : i = 0 := Nat.le_zero.mp hi
          subst hi0
          simp [signWalk]
          linarith [hD, hδR, abs_nonneg D]
      rw [hfilter, Finset.card_univ, Fintype.card_pi_const, card_signType]
      simp
  | succ k ih =>
      let e : (Fin (m * k) → SignType) × (Fin m → SignType) ≃
          (Fin (m * (k + 1)) → SignType) :=
        (Fin.appendEquiv (m * k) m).trans
          (Equiv.arrowCongr (finCongr (show m * (k + 1) = m * k + m from rfl).symm)
            (Equiv.refl SignType))
      have hiff : ∀ (ω : Fin (m * k) → SignType) (w : Fin m → SignType),
          Good m (k + 1) p δR D (e (ω, w)) ↔
            Good m k p δR D ω ∧
              BlockEv m p δR
                (D + (signWalk ω (m * k) : ℝ) - (p (m * k) - p 0)) (m * k) w := by
        intro ω w
        set W : Fin (m * (k + 1)) → SignType := e (ω, w)
        have hW : W = (Fin.append ω w) ∘ finCongr (show m * (k + 1) = m * k + m from rfl) := by
          simp only [W, e, Equiv.trans_apply]
          rfl
        have hleft : ∀ j ≤ m * k, signWalk W j = signWalk ω j := by
          intro j hj
          rw [hW, signWalk_finCongr, signWalk_append_left ω w j hj]
        have hmid : ∀ j, signWalk W (m * k + j) = signWalk ω (m * k) + signWalk w j := by
          intro j
          rw [hW, signWalk_finCongr, signWalk_append_mid ω w j]
        constructor
        · rintro ⟨hbound, hall⟩
          constructor
          · constructor
            · intro b hb
              have hb' : b ≤ k + 1 := by omega
              have h := hbound b hb'
              have hmb : m * b ≤ m * k := Nat.mul_le_mul_left m hb
              rwa [hleft (m * b) hmb] at h
            · intro i hi
              have hi' : i ≤ m * (k + 1) := le_trans hi (Nat.mul_le_mul_left m (Nat.le_succ k))
              have h := hall i hi'
              rwa [hleft i hi] at h
          · constructor
            · have h := hbound (k + 1) le_rfl
              have hsign : signWalk W (m * (k + 1)) = signWalk ω (m * k) + signWalk w m :=
                (signWalk_congr_index W (k := m * (k + 1)) (l := m * k + m)
                  (show m * (k + 1) = m * k + m from rfl)).trans (hmid m)
              rw [hsign] at h
              push_cast at h
              convert h using 2
              ring_nf
            · intro j hj
              have hle : m * k + j ≤ m * (k + 1) := by
                rw [show m * (k + 1) = m * k + m from rfl]
                omega
              have h := hall (m * k + j) hle
              rw [hmid j] at h
              push_cast at h
              convert h using 2
              ring
        · rintro ⟨⟨hbound_k, hall_k⟩, hend, hglob⟩
          constructor
          · intro b hb
            by_cases hbk : b ≤ k
            · have h := hbound_k b hbk
              have hmb : m * b ≤ m * k := Nat.mul_le_mul_left m hbk
              rwa [hleft (m * b) hmb]
            · have hb_eq : b = k + 1 := by omega
              subst hb_eq
              have hsign : signWalk W (m * (k + 1)) = signWalk ω (m * k) + signWalk w m :=
                (signWalk_congr_index W (k := m * (k + 1)) (l := m * k + m)
                  (show m * (k + 1) = m * k + m from rfl)).trans (hmid m)
              rw [hsign]
              push_cast
              convert hend using 2
              ring_nf
          · intro i hi
            by_cases hik : i ≤ m * k
            · have h := hall_k i hik
              rwa [hleft i hik]
            · have hi_gt : m * k < i := Nat.lt_of_not_ge hik
              let j := i - m * k
              have hj : j ≤ m := by
                have : i ≤ m * k + m := by
                  rw [← show m * (k + 1) = m * k + m from rfl]
                  exact hi
                omega
              have hi_eq : m * k + j = i := by omega
              have h := hglob j hj
              rw [← hi_eq, hmid j]
              push_cast
              convert h using 2
              ring
      have hcard : ((Finset.univ.filter fun ω : Fin (m * (k + 1)) → SignType =>
          Good m (k + 1) p δR D ω).card : ℝ) =
          ∑ ω : Fin (m * k) → SignType, ∑ w : Fin m → SignType,
            if Good m k p δR D ω ∧
              BlockEv m p δR
                (D + (signWalk ω (m * k) : ℝ) - (p (m * k) - p 0)) (m * k) w
            then (1 : ℝ) else 0 := by
        rw [card_eq_sum_ite (fun ω : Fin (m * (k + 1)) → SignType => Good m (k + 1) p δR D ω)]
        rw [← Equiv.sum_comp e
          (fun W : Fin (m * (k + 1)) → SignType => if Good m (k + 1) p δR D W then (1 : ℝ) else 0)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun w _ => ?_
        simp only [hiff ω w]
      have hterm : ∀ ω : Fin (m * k) → SignType,
          (∑ w : Fin m → SignType,
            if Good m k p δR D ω ∧
              BlockEv m p δR
                (D + (signWalk ω (m * k) : ℝ) - (p (m * k) - p 0)) (m * k) w
            then (1 : ℝ) else 0) ≥
          if Good m k p δR D ω then (3 : ℝ)^m / 48 else 0 := by
        intro ω
        by_cases hω : Good m k p δR D ω
        · simp only [hω, true_and, ite_true]
          have hD' : |D + (signWalk ω (m * k) : ℝ) - (p (m * k) - p 0)| ≤ δR / 2 :=
            hω.1 k le_rfl
          have hB := hblock _ hD' (m * k)
          rw [← card_eq_sum_ite (fun w : Fin m → SignType => BlockEv m p δR
            (D + (signWalk ω (m * k) : ℝ) - (p (m * k) - p 0)) (m * k) w)]
          exact hB
        · simp [hω]
      have hsum_ge : (∑ ω : Fin (m * k) → SignType, ∑ w : Fin m → SignType,
            if Good m k p δR D ω ∧
              BlockEv m p δR
                (D + (signWalk ω (m * k) : ℝ) - (p (m * k) - p 0)) (m * k) w
            then (1 : ℝ) else 0) ≥
          ∑ ω : Fin (m * k) → SignType,
            if Good m k p δR D ω then (3 : ℝ)^m / 48 else 0 :=
        Finset.sum_le_sum fun ω _ => hterm ω
      have hright : (∑ ω : Fin (m * k) → SignType,
            if Good m k p δR D ω then (3 : ℝ)^m / 48 else 0) =
          (3 : ℝ)^m / 48 * ((Finset.univ.filter fun ω : Fin (m * k) → SignType =>
            Good m k p δR D ω).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      have hih := ih D hD
      have hpow : (1 / 48 : ℝ)^(k + 1) * (3 : ℝ)^(m * (k + 1)) =
          (3 : ℝ)^m / 48 * ((1 / 48 : ℝ)^k * (3 : ℝ)^(m * k)) := by
        rw [pow_succ, show m * (k + 1) = m * k + m from rfl, pow_add]
        ring
      have hpos : (0 : ℝ) ≤ (3 : ℝ)^m / 48 := by positivity
      have hmul : (3 : ℝ)^m / 48 * ((1 / 48 : ℝ)^k * (3 : ℝ)^(m * k)) ≤
          (3 : ℝ)^m / 48 * ((Finset.univ.filter fun ω : Fin (m * k) → SignType =>
            Good m k p δR D ω).card : ℝ) :=
        mul_le_mul_of_nonneg_left hih hpos
      rw [hcard]
      calc (1 / 48 : ℝ)^(k + 1) * (3 : ℝ)^(m * (k + 1))
          = (3 : ℝ)^m / 48 * ((1 / 48 : ℝ)^k * (3 : ℝ)^(m * k)) := hpow
        _ ≤ (3 : ℝ)^m / 48 * ((Finset.univ.filter fun ω : Fin (m * k) → SignType =>
              Good m k p δR D ω).card : ℝ) := hmul
        _ = ∑ ω : Fin (m * k) → SignType,
              if Good m k p δR D ω then (3 : ℝ)^m / 48 else 0 := hright.symm
        _ ≤ ∑ ω : Fin (m * k) → SignType, ∑ w : Fin m → SignType,
              if Good m k p δR D ω ∧
                BlockEv m p δR
                  (D + (signWalk ω (m * k) : ℝ) - (p (m * k) - p 0)) (m * k) w
              then (1 : ℝ) else 0 := hsum_ge

/-- **The walk follows any profile.** At the scale `R` in space and `R ^ 2` in time, the walk with
uniform steps in `{-1, 0, 1}` stays within `δ R` of any `M`-Lipschitz profile started at `0`
during the time `A R ^ 2`, with a probability bounded below, uniformly in the profile and in `R`. -/
theorem exists_le_card_signWalk_near (δ A : ℝ) (hδ : 0 < δ) (hA : 0 ≤ A) (M : ℝ≥0) :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ N : ℕ, (N : ℝ) ≤ A * R ^ 2 →
      ∀ φ : ℝ → ℝ, LipschitzWith M φ → φ 0 = 0 →
        c * 3 ^ N ≤ (Finset.univ.filter fun ε : Fin N → SignType =>
          ∀ i ≤ N, |(signWalk ε i : ℝ) - R * φ (i / R ^ 2)| ≤ δ * R).card := by
  classical
  let MR : ℝ := (M : ℝ)
  have hMR : 0 ≤ MR := M.coe_nonneg
  have hMplus : 0 < MR + 1 := by positivity
  let η : ℝ := min 1 (min (δ / (4 * (MR + 1)))
    (min ((1 / (4 * (MR + 1)))^2) (δ^2 / 512)))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηa : η ≤ δ / (4 * (MR + 1)) := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hηb : η ≤ (1 / (4 * (MR + 1)))^2 := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc : η ≤ δ^2 / 512 := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηpos : 0 < η := by
    have h1 : (0 : ℝ) < 1 := one_pos
    have h2 : (0 : ℝ) < δ / (4 * (MR + 1)) := by positivity
    have h3 : (0 : ℝ) < (1 / (4 * (MR + 1)))^2 := by positivity
    have h4 : (0 : ℝ) < δ^2 / 512 := by positivity
    exact lt_min h1 (lt_min h2 (lt_min h3 h4))
  have hη0 : 0 ≤ η := hηpos.le
  have hratio : MR / (MR + 1) ≤ 1 := by
    rw [div_le_one hMplus]
    linarith
  have ha : MR * η ≤ δ / 4 := by
    calc MR * η ≤ MR * (δ / (4 * (MR + 1))) := by gcongr
      _ = δ / 4 * (MR / (MR + 1)) := by field_simp
      _ ≤ δ / 4 := by
        have hδ4 : 0 ≤ δ / 4 := by positivity
        nlinarith [hratio, hδ4]
  have hsqrt_le : Real.sqrt η ≤ 1 / (4 * (MR + 1)) := by
    calc Real.sqrt η ≤ Real.sqrt ((1 / (4 * (MR + 1)))^2) := Real.sqrt_le_sqrt hηb
      _ = 1 / (4 * (MR + 1)) := by
        rw [Real.sqrt_sq (by positivity)]
  have hb : MR * Real.sqrt η ≤ 1 / 4 := by
    calc MR * Real.sqrt η ≤ MR * (1 / (4 * (MR + 1))) := by gcongr
      _ = 1 / 4 * (MR / (MR + 1)) := by field_simp
      _ ≤ 1 / 4 := by
        have h14 : (0 : ℝ) ≤ 1 / 4 := by norm_num
        nlinarith [hratio, h14]
  have hMη_le_sqrt : MR * η ≤ Real.sqrt (η / 6) := by
    have hsq_sqrt : (Real.sqrt η)^2 = η := Real.sq_sqrt hη0
    have hM2η : MR^2 * η ≤ 1 / 16 := by
      have h1 : (MR * Real.sqrt η)^2 ≤ (1 / 4)^2 := by
        have h0 : 0 ≤ MR * Real.sqrt η := mul_nonneg hMR (Real.sqrt_nonneg η)
        nlinarith [hb, h0]
      nlinarith [h1, hsq_sqrt]
    have hsq : (MR * η)^2 ≤ η / 6 := by
      have hsq2 : (MR * η)^2 = (MR^2 * η) * η := by ring
      rw [hsq2]
      nlinarith [hM2η, hηpos]
    rw [← Real.sqrt_sq (mul_nonneg hMR hη0)]
    exact Real.sqrt_le_sqrt hsq
  obtain ⟨k0, hk0⟩ := exists_nat_ge (2 * A / η)
  let k : ℕ := max 1 k0
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkA : 2 * A / η ≤ (k : ℝ) := le_trans hk0 (Nat.cast_le.mpr (le_max_right _ _))
  let R₀ : ℝ := max 1 (2 / η)
  refine ⟨(1 / 48 : ℝ)^k, by positivity, R₀, ?_, ?_⟩
  · exact le_max_left _ _
  · intro R hR N hN φ hφ hφ0
    have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
    have hRge : 2 / η ≤ R := le_trans (le_max_right _ _) hR
    have hRpos : 0 < R := by positivity
    have hRnonneg : 0 ≤ R := hRpos.le
    have hηR2_ge2 : 2 ≤ η * R^2 := by
      have hR2 : (2 / η)^2 ≤ R^2 := by
        simpa [sq] using mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 2 / η) hRge
      have hmul : η * (2 / η)^2 ≤ η * R^2 := by
        have := mul_le_mul_of_nonneg_left hR2 hη0
        linarith
      have hcalc : η * (2 / η)^2 = 4 / η := by field_simp; ring
      have h4η : (4 : ℝ) ≤ 4 / η := by
        rw [le_div_iff₀ hηpos]
        nlinarith [hη1]
      linarith
    let m : ℕ := ⌊η * R^2⌋₊
    have hm_ge_half : η * R^2 / 2 ≤ (m : ℝ) := by
      have hlt := Nat.sub_one_lt_floor (η * R^2)
      dsimp [m]
      linarith
    have hm_le : (m : ℝ) ≤ η * R^2 := Nat.floor_le (by positivity)
    have hm1 : 1 ≤ m := by
      rw [Nat.one_le_floor_iff]
      linarith
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hδR : 0 < δ * R := mul_pos hδ hRpos
    have hμL : MR * η * R ≤ δ * R / 4 := by
      have := ha
      nlinarith [hRpos]
    have hμsqrt : MR * η * R ≤ Real.sqrt ((m : ℝ) / 3) := by
      have hm3 : (η * R^2 / 2) / 3 ≤ (m : ℝ) / 3 := by linarith
      have hsqrt_ge : Real.sqrt ((η * R^2 / 2) / 3) ≤ Real.sqrt ((m : ℝ) / 3) :=
        Real.sqrt_le_sqrt hm3
      have hcalc : Real.sqrt ((η * R^2 / 2) / 3) = R * Real.sqrt (η / 6) := by
        have hEq : (η * R^2 / 2) / 3 = R^2 * (η / 6) := by ring
        rw [hEq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hRnonneg]
      calc MR * η * R = R * (MR * η) := by ring
        _ ≤ R * Real.sqrt (η / 6) := by gcongr
        _ = Real.sqrt ((η * R^2 / 2) / 3) := hcalc.symm
        _ ≤ Real.sqrt ((m : ℝ) / 3) := hsqrt_ge
    have hmax : 2 * (m : ℝ) / (3 * (δ * R / 4)^2) ≤ 1 / 48 := by
      have h1 : 2 * (m : ℝ) / (3 * (δ * R / 4)^2) ≤
          2 * (η * R^2) / (3 * (δ * R / 4)^2) := by gcongr
      have h2 : 2 * (η * R^2) / (3 * (δ * R / 4)^2) = 32 * η / (3 * δ^2) := by
        field_simp [hδ.ne', hRpos.ne']; ring
      have h3 : 32 * η / (3 * δ^2) ≤ 1 / 48 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * δ^2)]
        nlinarith [hηc, hδ]
      linarith
    let p : ℕ → ℝ := fun i => R * φ ((i : ℝ) / R^2)
    have hp0 : p 0 = 0 := by simp [p, hφ0]
    have hp_osc : ∀ t i : ℕ, i ≤ m → |p (t + i) - p t| ≤ MR * η * R := by
      intro t i hi
      have hi_le : (i : ℝ) ≤ η * R^2 := by
        have him : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
        linarith
      have hdiff : (((t + i : ℕ) : ℝ) / R^2) - ((t : ℝ) / R^2) = (i : ℝ) / R^2 := by
        push_cast
        ring
      have hlip : |φ (((t + i : ℕ) : ℝ) / R^2) - φ ((t : ℝ) / R^2)| ≤
          MR * ((i : ℝ) / R^2) := by
        have h := hφ.dist_le_mul (((t + i : ℕ) : ℝ) / R^2) ((t : ℝ) / R^2)
        rw [Real.dist_eq, Real.dist_eq] at h
        have hMR_eq : (M : ℝ) = MR := rfl
        rw [hMR_eq, hdiff, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) / R^2)] at h
        exact h
      have hp_eq : p (t + i) - p t =
          R * (φ (((t + i : ℕ) : ℝ) / R^2) - φ ((t : ℝ) / R^2)) := by
        simp only [p, Nat.cast_add]
        ring
      rw [hp_eq, abs_mul, abs_of_nonneg hRnonneg]
      calc R * |φ (((t + i : ℕ) : ℝ) / R^2) - φ ((t : ℝ) / R^2)|
          ≤ R * (MR * ((i : ℝ) / R^2)) := by gcongr
        _ = MR * (i : ℝ) / R := by field_simp [hRpos.ne']
        _ ≤ MR * η * R := by
            have hir : (i : ℝ) / R ≤ η * R := by
              rw [div_le_iff₀ hRpos]
              calc (i : ℝ) ≤ η * R^2 := hi_le
                _ = η * R * R := by ring
            calc MR * (i : ℝ) / R = MR * ((i : ℝ) / R) := by rw [mul_div_assoc]
              _ ≤ MR * (η * R) := mul_le_mul_of_nonneg_left hir hMR
              _ = MR * η * R := by ring
    have hblock : ∀ (D' : ℝ), |D'| ≤ δ * R / 2 → ∀ t : ℕ,
        ((Finset.univ.filter fun w : Fin m → SignType =>
          BlockEv m p (δ * R) D' t w).card : ℝ) ≥ (3 : ℝ)^m / 48 := by
      intro D' hD' t
      rw [filter_BlockEv]
      exact card_blockEvent_ge m hm1 (δ * R) (MR * η * R) hδR hμL hμsqrt hmax
        D' hD' p t (fun i hi => hp_osc t i hi)
    have hsteer : ((Finset.univ.filter fun ω : Fin (m * k) → SignType =>
        Good m k p (δ * R) 0 ω).card : ℝ) ≥ (1 / 48 : ℝ)^k * (3 : ℝ)^(m * k) := by
      have hD0 : |(0 : ℝ)| ≤ δ * R / 2 := by rw [abs_zero]; linarith [hδR]
      exact card_steer_aux m (δ * R) hδR p hblock k 0 hD0
    have hNm : N ≤ m * k := by
      have hAR2 : A * R^2 ≤ (2 * A / η) * (m : ℝ) := by
        have hfac : 0 ≤ 2 * A / η := by positivity
        calc A * R^2 = (2 * A / η) * (η * R^2 / 2) := by
              field_simp [hηpos.ne']
          _ ≤ (2 * A / η) * (m : ℝ) := by gcongr
      have hmul : (2 * A / η) * (m : ℝ) ≤ (k : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hkA hm_nonneg
      have hNreal : (N : ℝ) ≤ (m * k : ℝ) := by
        calc (N : ℝ) ≤ A * R^2 := hN
          _ ≤ (2 * A / η) * (m : ℝ) := hAR2
          _ ≤ (k : ℝ) * (m : ℝ) := hmul
          _ = (m * k : ℝ) := by ring
      exact_mod_cast hNreal
    let GoodM := Finset.univ.filter fun ω : Fin (m * k) → SignType => Good m k p (δ * R) 0 ω
    let GoodN := Finset.univ.filter fun ε : Fin N → SignType =>
      ∀ i ≤ N, |(signWalk ε i : ℝ) - R * φ ((i : ℝ) / R^2)| ≤ δ * R
    have hsub : GoodM ⊆ Finset.univ.filter (fun ω : Fin (m * k) → SignType =>
        (splitEquiv hNm ω).1 ∈ GoodN) := by
      intro ω hω
      simp only [GoodM, GoodN, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      intro i hi
      have hi' : i ≤ m * k := le_trans hi hNm
      have hglob := hω.2 i hi'
      have hsign := signWalk_prefix hNm ω i hi
      rw [hsign, hp0] at hglob
      simp only [zero_add, sub_zero] at hglob
      simpa [p] using hglob
    have hpre_card : ((Finset.univ.filter fun ω : Fin (m * k) → SignType =>
        (splitEquiv hNm ω).1 ∈ GoodN).card : ℝ) = (GoodN.card : ℝ) * (3 : ℝ)^(m * k - N) := by
      rw [card_eq_sum_ite (fun ω : Fin (m * k) → SignType => (splitEquiv hNm ω).1 ∈ GoodN)]
      rw [← Equiv.sum_comp (splitEquiv hNm).symm
        (fun ω : Fin (m * k) → SignType => if (splitEquiv hNm ω).1 ∈ GoodN then (1 : ℝ) else 0)]
      rw [Fintype.sum_prod_type]
      have hsimp : ∀ (ε : Fin N → SignType) (v : Fin (m * k - N) → SignType),
          (if (splitEquiv hNm ((splitEquiv hNm).symm (ε, v))).1 ∈ GoodN then (1 : ℝ) else 0)
            = if ε ∈ GoodN then (1 : ℝ) else 0 := by
        intro ε v
        simp
      simp_rw [hsimp]
      have hinner : ∀ ε : Fin N → SignType,
          (∑ v : Fin (m * k - N) → SignType, if ε ∈ GoodN then (1 : ℝ) else 0) =
            (3 : ℝ)^(m * k - N) * (if ε ∈ GoodN then (1 : ℝ) else 0) := by
        intro ε
        by_cases hε : ε ∈ GoodN
        · simp only [hε, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_pi_const,
            card_signType]
          simp [nsmul_eq_mul]
        · simp [hε]
      simp_rw [hinner, ← Finset.mul_sum]
      have hGoodN_sum : (GoodN.card : ℝ) =
          ∑ ε : Fin N → SignType, if ε ∈ GoodN then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hGoodN_sum]
      ring
    have hcard_le : (GoodM.card : ℝ) ≤ (GoodN.card : ℝ) * (3 : ℝ)^(m * k - N) := by
      have h1 : GoodM.card ≤ (Finset.univ.filter fun ω : Fin (m * k) → SignType =>
          (splitEquiv hNm ω).1 ∈ GoodN).card := Finset.card_le_card hsub
      have h2 : (GoodM.card : ℝ) ≤ ((Finset.univ.filter fun ω : Fin (m * k) → SignType =>
          (splitEquiv hNm ω).1 ∈ GoodN).card : ℝ) := by exact_mod_cast h1
      rwa [hpre_card] at h2
    have h3pos : (0 : ℝ) < (3 : ℝ)^(m * k - N) := by positivity
    have hcomb' : ((1 / 48 : ℝ)^k * (3 : ℝ)^N) * (3 : ℝ)^(m * k - N) ≤
        (GoodN.card : ℝ) * (3 : ℝ)^(m * k - N) := by
      calc ((1 / 48 : ℝ)^k * (3 : ℝ)^N) * (3 : ℝ)^(m * k - N)
          = (1 / 48 : ℝ)^k * (3 : ℝ)^(m * k) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hNm]
        _ ≤ (GoodM.card : ℝ) := hsteer
        _ ≤ (GoodN.card : ℝ) * (3 : ℝ)^(m * k - N) := hcard_le
    have hfinal : (1 / 48 : ℝ)^k * (3 : ℝ)^N ≤ (GoodN.card : ℝ) :=
      le_of_mul_le_mul_right hcomb' h3pos
    simpa [GoodN] using hfinal

end BrownianMap

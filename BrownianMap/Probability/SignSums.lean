/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Order

/-!
# Even moments of sums of signs

We bound the even moments of sums of independent uniform signs in `{-1, 0, 1}` with coefficients
in `[-1, 1]`.
-/

@[expose] public section

namespace BrownianMap

private lemma sum_mul_apply_of_indep {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (F : (ι → SignType) → ℝ)
    (hF : ∀ (ε : ι → SignType) (t : SignType), F (Function.update ε j t) = F ε)
    (g : SignType → ℝ) :
    ∑ ε : ι → SignType, F ε * g (ε j) =
      (∑ ε : ι → SignType, F ε) * (∑ t : SignType, g t) / 3 := by
  let e := Equiv.piSplitAt j (fun _ : ι => SignType)
  let C : ℝ := ∑ f : ({i : ι // i ≠ j} → SignType), F (e.symm (0, f))
  have hcard : Fintype.card SignType = 3 := by decide
  have hupd : ∀ (t : SignType) (f : ({i : ι // i ≠ j} → SignType)),
      e.symm (t, f) = Function.update (e.symm (0, f)) j t := by
    intro t f
    ext i
    by_cases hij : i = j
    · subst hij
      simp [e, Equiv.piSplitAt_symm_apply]
    · simp [e, Equiv.piSplitAt_symm_apply, hij]
  have hjsymm : ∀ (t : SignType) (f : ({i : ι // i ≠ j} → SignType)),
      (e.symm (t, f)) j = t := by
    intro t f
    simp [e, Equiv.piSplitAt_symm_apply]
  have hsum_total : (∑ ε : ι → SignType, F ε) = 3 * C := by
    calc ∑ ε : ι → SignType, F ε
        = ∑ p : SignType × ({i : ι // i ≠ j} → SignType), F (e.symm p) := by
          refine Fintype.sum_equiv e _ _ ?_
          intro ε
          show F ε = F (e.symm (e ε))
          rw [e.symm_apply_apply]
      _ = ∑ t : SignType, ∑ f : ({i : ι // i ≠ j} → SignType), F (e.symm (t, f)) :=
          Fintype.sum_prod_type _
      _ = ∑ t : SignType, C := by
          congr 1
          funext t
          unfold C
          congr 1
          funext f
          rw [hupd, hF]
      _ = 3 * C := by
          rw [Finset.sum_const, Finset.card_univ, hcard]
          simp [nsmul_eq_mul]
  have hsum_mul : (∑ ε : ι → SignType, F ε * g (ε j)) = C * ∑ t : SignType, g t := by
    calc ∑ ε : ι → SignType, F ε * g (ε j)
        = ∑ p : SignType × ({i : ι // i ≠ j} → SignType),
            F (e.symm p) * g ((e.symm p) j) := by
          refine Fintype.sum_equiv e _ _ ?_
          intro ε
          show F ε * g (ε j) =
            F (e.symm (e ε)) * g ((e.symm (e ε)) j)
          rw [e.symm_apply_apply]
      _ = ∑ t : SignType, ∑ f : ({i : ι // i ≠ j} → SignType),
            F (e.symm (t, f)) * g ((e.symm (t, f)) j) :=
          Fintype.sum_prod_type _
      _ = ∑ t : SignType, ∑ f : ({i : ι // i ≠ j} → SignType),
            F (e.symm (0, f)) * g t := by
          congr 1
          funext t
          congr 1
          funext f
          rw [hjsymm, hupd, hF]
      _ = ∑ t : SignType, C * g t := by
          congr 1
          funext t
          unfold C
          rw [Finset.sum_mul]
      _ = C * ∑ t : SignType, g t := by
          rw [Finset.mul_sum]
  rw [hsum_mul, hsum_total]
  ring

private lemma sum_range_two_mul_eq {f : ℕ → ℝ} (m : ℕ)
    (hodd : ∀ l, f (2 * l + 1) = 0) :
    ∑ r ∈ Finset.range (2 * m + 1), f r = f 0 + ∑ l ∈ Finset.range m, f (2 * (l + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [ih]
    rw [Finset.sum_range_succ]
    have hodd_m : f (2 * m + 1) = 0 := hodd m
    have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [h2, hodd_m]
    ring

private lemma sum_signType_pow_odd (l : ℕ) :
    ∑ t : SignType, ((t : ℝ) ^ (2 * l + 1)) = 0 := by
  have huniv : (Finset.univ : Finset SignType) = {0, -1, 1} := by decide
  simp [huniv, SignType.coe_zero, SignType.coe_one]
  have hneg : (-1 : ℝ) ^ (2 * l + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hneg]
  norm_num

private lemma sum_signType_pow_even (l : ℕ) :
    ∑ t : SignType, ((t : ℝ) ^ (2 * (l + 1))) = 2 := by
  have huniv : (Finset.univ : Finset SignType) = {0, -1, 1} := by decide
  simp [huniv, SignType.coe_zero, SignType.coe_one]
  norm_num

private lemma pow_succ_sub_ge (k : ℝ) (hk : 0 ≤ k) (m : ℕ) :
    (k + 1) ^ m ≤ (k + 1) ^ (m + 1) - k ^ (m + 1) := by
  cases m with
  | zero => norm_num
  | succ m =>
    have hmul : k ^ (m + 1) * k ≤ (k + 1) ^ (m + 1) * k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk (by linarith) (m + 1)) hk
    have h1 : (k + 1) ^ (m + 2) = (k + 1) ^ (m + 1) * k + (k + 1) ^ (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      ring
    have h2 : k ^ (m + 2) = k ^ (m + 1) * k := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
    rw [h1, h2]
    linarith

private lemma even_pow_le_one {x : ℝ} (hx : |x| ≤ 1) (l : ℕ) : x ^ (2 * (l + 1)) ≤ 1 := by
  have hx2 : x ^ 2 ≤ 1 := by
    have h1 : |x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    simpa [sq_abs] using h1
  rw [pow_mul]
  exact pow_le_one₀ (sq_nonneg x) hx2

private theorem exists_sum_signType_pow_le_aux.{u} (m : ℕ) :
    ∃ K : ℝ, ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (s : Finset ι) (a : ι → ℝ),
      (∀ i, |a i| ≤ 1) →
      ∑ ε : ι → SignType, (∑ i ∈ s, a i * (ε i : ℝ)) ^ (2 * m) ≤
        K * (s.card : ℝ) ^ m * 3 ^ Fintype.card ι := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m
    · refine ⟨1, ?_⟩
      intro ι _ _ s a ha
      have hcard_sign : Fintype.card SignType = 3 := by decide
      have hcard : Fintype.card (ι → SignType) = 3 ^ Fintype.card ι := by
        rw [Fintype.card_fun, hcard_sign]
      calc ∑ ε : ι → SignType, (∑ i ∈ s, a i * (ε i : ℝ)) ^ (2 * 0)
          = ∑ _ε : ι → SignType, (1 : ℝ) := by simp
        _ = (Fintype.card (ι → SignType) : ℝ) := by simp
        _ = (3 : ℝ) ^ Fintype.card ι := by rw [hcard]; norm_cast
        _ ≤ 1 * (s.card : ℝ) ^ 0 * (3 : ℝ) ^ Fintype.card ι := by simp
    · choose K0 hK0 using fun l : Fin (m + 1) => ih l.1 l.2
      let K : Fin (m + 1) → ℝ := fun l => |K0 l|
      let C : ℝ := ∑ l ∈ Finset.range (m + 1),
        (Nat.choose (2 * (m + 1)) (2 * (l + 1)) : ℝ) * (2 / 3) * K ⟨m - l, by omega⟩
      have hC_nonneg : 0 ≤ C := by
        unfold C
        refine Finset.sum_nonneg fun l hl => ?_
        have hKnonneg : 0 ≤ K ⟨m - l, by omega⟩ := by
          unfold K; exact abs_nonneg _
        positivity
      let Km : ℝ := C + 1
      have hKm_ge_C : C ≤ Km := by unfold Km; linarith
      have hKm_nonneg : 0 ≤ Km := by unfold Km; linarith
      refine ⟨Km, ?_⟩
      intro ι _ _ s a ha
      have hK : ∀ l : Fin (m + 1), ∀ (s : Finset ι) (a : ι → ℝ), (∀ i, |a i| ≤ 1) →
          ∑ ε : ι → SignType, (∑ i ∈ s, a i * (ε i : ℝ)) ^ (2 * (l : ℕ)) ≤
            K l * (s.card : ℝ) ^ (l : ℕ) * 3 ^ Fintype.card ι := by
        intro l s a ha
        calc ∑ ε : ι → SignType, (∑ i ∈ s, a i * (ε i : ℝ)) ^ (2 * (l : ℕ))
            ≤ K0 l * (s.card : ℝ) ^ (l : ℕ) * 3 ^ Fintype.card ι := hK0 l ι s a ha
          _ ≤ K l * (s.card : ℝ) ^ (l : ℕ) * 3 ^ Fintype.card ι := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              unfold K
              exact le_abs_self (K0 l)
      induction s using Finset.induction with
      | empty =>
        simp
      | @insert j s' hj ih_s =>
        set N : ℕ := Fintype.card ι with hN
        set n : ℕ := 2 * (m + 1) with hn
        set X : (ι → SignType) → ℝ := fun ε => ∑ i ∈ s', a i * (ε i : ℝ) with hXdef
        set Z : (ι → SignType) → ℝ := fun ε => a j * (ε j : ℝ) with hZdef
        set term : ℕ → ℝ := fun r =>
          (Nat.choose n r : ℝ) * (a j) ^ r *
            ∑ ε : ι → SignType, X ε ^ (n - r) * (ε j : ℝ) ^ r with hterm
        have hinner : ∀ ε : ι → SignType,
            (∑ i ∈ insert j s', a i * (ε i : ℝ)) = Z ε + X ε := by
          intro ε
          rw [Finset.sum_insert hj]
        have hstep1 : (∑ ε : ι → SignType, (Z ε + X ε) ^ n) =
            ∑ r ∈ Finset.range (n + 1), term r := by
          have hbinom : ∀ ε : ι → SignType,
              (Z ε + X ε) ^ n =
                ∑ r ∈ Finset.range (n + 1), (Z ε) ^ r * (X ε) ^ (n - r) * (Nat.choose n r : ℝ) := by
            intro ε
            exact add_pow (Z ε) (X ε) n
          simp_rw [hbinom]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r hr => ?_
          simp only [hterm]
          have hZ : ∀ ε : ι → SignType, (Z ε) ^ r = (a j) ^ r * (ε j : ℝ) ^ r := by
            intro ε
            simp [Z, mul_pow]
          calc ∑ ε : ι → SignType, (Z ε) ^ r * (X ε) ^ (n - r) * (Nat.choose n r : ℝ)
              = ∑ ε : ι → SignType,
                  ((a j) ^ r * (ε j : ℝ) ^ r) * (X ε) ^ (n - r) * (Nat.choose n r : ℝ) := by
                simp_rw [hZ]
            _ = ∑ ε : ι → SignType,
                  (Nat.choose n r : ℝ) * (a j) ^ r * (X ε ^ (n - r) * (ε j : ℝ) ^ r) := by
                congr 1
                funext ε
                ring
            _ = (Nat.choose n r : ℝ) * (a j) ^ r *
                  ∑ ε : ι → SignType, X ε ^ (n - r) * (ε j : ℝ) ^ r := by
                rw [Finset.mul_sum]
        have hodd : ∀ l, term (2 * l + 1) = 0 := by
          intro l
          simp only [hterm]
          have h_indep : ∀ (ε : ι → SignType) (t : SignType),
              X (Function.update ε j t) ^ (n - (2 * l + 1)) =
                X ε ^ (n - (2 * l + 1)) := by
            intro ε t
            congr 1
            simp only [X]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i ≠ j := fun h => hj (h ▸ hi)
            simp [hij]
          have hid := sum_mul_apply_of_indep j (fun ε => X ε ^ (n - (2 * l + 1))) h_indep
            (fun t => (t : ℝ) ^ (2 * l + 1))
          rw [hid, sum_signType_pow_odd l]
          ring
        have hstep2 : (∑ r ∈ Finset.range (n + 1), term r) =
            term 0 + ∑ l ∈ Finset.range (m + 1), term (2 * (l + 1)) := by
          have hn' : n + 1 = 2 * (m + 1) + 1 := by omega
          rw [hn']
          exact sum_range_two_mul_eq (m + 1) hodd
        have hterm0 : term 0 = ∑ ε : ι → SignType, X ε ^ n := by
          simp only [hterm]
          simp
        have hkpow_le : ∀ l ∈ Finset.range (m + 1),
            (s'.card : ℝ) ^ (m - l) ≤ ((s'.card : ℝ) + 1) ^ m := by
          intro l hl
          have hl_le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          have hk0 : (0 : ℝ) ≤ (s'.card : ℝ) := by positivity
          have h1 : (s'.card : ℝ) ^ (m - l) ≤ ((s'.card : ℝ) + 1) ^ (m - l) := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            linarith
          have h2 : ((s'.card : ℝ) + 1) ^ (m - l) ≤ ((s'.card : ℝ) + 1) ^ m := by
            refine pow_le_pow_right₀ ?_ ?_
            · linarith
            · omega
          exact h1.trans h2
        have hterm_even_bound : ∀ l ∈ Finset.range (m + 1),
            term (2 * (l + 1)) ≤
              (Nat.choose n (2 * (l + 1)) : ℝ) * (2 / 3) * K ⟨m - l, by omega⟩ *
                ((s'.card : ℝ) + 1) ^ m * 3 ^ Fintype.card ι := by
          intro l hl
          have hl_le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          simp only [hterm]
          have hexp : n - (2 * (l + 1)) = 2 * (m - l) := by omega
          rw [hexp]
          have h_indep : ∀ (ε : ι → SignType) (t : SignType),
              X (Function.update ε j t) ^ (2 * (m - l)) =
                X ε ^ (2 * (m - l)) := by
            intro ε t
            congr 1
            simp only [X]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i ≠ j := fun h => hj (h ▸ hi)
            simp [hij]
          have hid := sum_mul_apply_of_indep j (fun ε => X ε ^ (2 * (m - l))) h_indep
            (fun t => (t : ℝ) ^ (2 * (l + 1)))
          rw [hid, sum_signType_pow_even l]
          have hsum_le := hK ⟨m - l, by omega⟩ s' a ha
          have hsum_le' : (∑ ε : ι → SignType, X ε ^ (2 * (m - l))) ≤
              K ⟨m - l, by omega⟩ * (s'.card : ℝ) ^ (m - l) * 3 ^ Fintype.card ι := by
            simpa [X] using hsum_le
          have hpow_le_one : (a j) ^ (2 * (l + 1)) ≤ 1 := even_pow_le_one (ha j) l
          have hk_le := hkpow_le l hl
          have hKnonneg : 0 ≤ K ⟨m - l, by omega⟩ := by unfold K; exact abs_nonneg _
          have hchoose_nonneg : 0 ≤ (Nat.choose n (2 * (l + 1)) : ℝ) := by positivity
          have hsum_nonneg : 0 ≤ ∑ ε : ι → SignType, X ε ^ (2 * (m - l)) := by
            refine Finset.sum_nonneg fun ε _ => ?_
            rw [pow_mul]
            positivity
          have h3_nonneg : 0 ≤ (3 : ℝ) ^ Fintype.card ι := by positivity
          have hk_scaled : K ⟨m - l, by omega⟩ * (s'.card : ℝ) ^ (m - l) * 3 ^ Fintype.card ι ≤
              K ⟨m - l, by omega⟩ * ((s'.card : ℝ) + 1) ^ m * 3 ^ Fintype.card ι := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hk_le hKnonneg
          have hpart1 : (Nat.choose n (2 * (l + 1)) : ℝ) * (a j) ^ (2 * (l + 1)) ≤
              (Nat.choose n (2 * (l + 1)) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hpow_le_one hchoose_nonneg
          have hpart2 : (∑ ε : ι → SignType, X ε ^ (2 * (m - l))) * 2 / 3 ≤
              (K ⟨m - l, by omega⟩ * ((s'.card : ℝ) + 1) ^ m * 3 ^ Fintype.card ι) * 2 / 3 := by
            gcongr
            exact hsum_le'.trans hk_scaled
          calc (Nat.choose n (2 * (l + 1)) : ℝ) * (a j) ^ (2 * (l + 1)) *
                ((∑ ε : ι → SignType, X ε ^ (2 * (m - l))) * 2 / 3)
              ≤ ((Nat.choose n (2 * (l + 1)) : ℝ) * 1) *
                ((K ⟨m - l, by omega⟩ * ((s'.card : ℝ) + 1) ^ m * 3 ^ Fintype.card ι) * 2 / 3) :=
                mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
            _ = (Nat.choose n (2 * (l + 1)) : ℝ) * (2 / 3) * K ⟨m - l, by omega⟩ *
                ((s'.card : ℝ) + 1) ^ m * 3 ^ Fintype.card ι := by
                ring
        have hsum_even : (∑ l ∈ Finset.range (m + 1), term (2 * (l + 1))) ≤
            C * ((s'.card : ℝ) + 1) ^ m * 3 ^ Fintype.card ι := by
          calc ∑ l ∈ Finset.range (m + 1), term (2 * (l + 1))
              ≤ ∑ l ∈ Finset.range (m + 1),
                  (Nat.choose n (2 * (l + 1)) : ℝ) * (2 / 3) * K ⟨m - l, by omega⟩ *
                    ((s'.card : ℝ) + 1) ^ m * 3 ^ Fintype.card ι :=
                Finset.sum_le_sum hterm_even_bound
            _ = (∑ l ∈ Finset.range (m + 1),
                  (Nat.choose n (2 * (l + 1)) : ℝ) * (2 / 3) * K ⟨m - l, by omega⟩) *
                  (((s'.card : ℝ) + 1) ^ m * 3 ^ Fintype.card ι) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun l hl => ?_
                ring
            _ = C * ((s'.card : ℝ) + 1) ^ m * 3 ^ Fintype.card ι := by
                have hCeq : (∑ l ∈ Finset.range (m + 1),
                    (Nat.choose n (2 * (l + 1)) : ℝ) * (2 / 3) * K ⟨m - l, by omega⟩) = C := by
                  unfold C
                  rw [hn]
                rw [hCeq]
                ring
        have hterm0_bound : term 0 ≤ Km * (s'.card : ℝ) ^ (m + 1) * 3 ^ Fintype.card ι := by
          rw [hterm0]
          have := ih_s
          have hn' : n = 2 * (m + 1) := hn
          rw [hn']
          exact this
        calc ∑ ε : ι → SignType, (∑ i ∈ insert j s', a i * (ε i : ℝ)) ^ (2 * (m + 1))
            = ∑ ε : ι → SignType, (Z ε + X ε) ^ n := by
                rw [hn]
                refine Finset.sum_congr rfl fun ε _ => ?_
                rw [hinner]
            _ = ∑ r ∈ Finset.range (n + 1), term r := hstep1
            _ = term 0 + ∑ l ∈ Finset.range (m + 1), term (2 * (l + 1)) := hstep2
            _ ≤ Km * (s'.card : ℝ) ^ (m + 1) * 3 ^ Fintype.card ι +
                C * ((s'.card : ℝ) + 1) ^ m * 3 ^ Fintype.card ι :=
                add_le_add hterm0_bound hsum_even
            _ ≤ Km * (((insert j s').card : ℝ)) ^ (m + 1) * 3 ^ Fintype.card ι := by
                rw [Finset.card_insert_of_notMem hj]
                push_cast
                have hk_nonneg : 0 ≤ (s'.card : ℝ) := by positivity
                have hpow_sub : ((s'.card : ℝ) + 1) ^ m ≤
                    ((s'.card : ℝ) + 1) ^ (m + 1) - (s'.card : ℝ) ^ (m + 1) :=
                  pow_succ_sub_ge (s'.card : ℝ) hk_nonneg m
                have hA_nonneg : 0 ≤ (3 : ℝ) ^ Fintype.card ι := by positivity
                have hinner_ineq : Km * (s'.card : ℝ) ^ (m + 1) +
                    C * ((s'.card : ℝ) + 1) ^ m ≤
                    Km * ((s'.card : ℝ) + 1) ^ (m + 1) := by
                  have h1 : C * ((s'.card : ℝ) + 1) ^ m ≤
                      Km * ((s'.card : ℝ) + 1) ^ m := by
                    refine mul_le_mul_of_nonneg_right hKm_ge_C ?_
                    positivity
                  have h2 : Km * ((s'.card : ℝ) + 1) ^ m ≤
                      Km * (((s'.card : ℝ) + 1) ^ (m + 1) - (s'.card : ℝ) ^ (m + 1)) := by
                    refine mul_le_mul_of_nonneg_left hpow_sub hKm_nonneg
                  linarith
                calc Km * (s'.card : ℝ) ^ (m + 1) * (3 : ℝ) ^ Fintype.card ι +
                      C * ((s'.card : ℝ) + 1) ^ m * (3 : ℝ) ^ Fintype.card ι
                    = (Km * (s'.card : ℝ) ^ (m + 1) +
                        C * ((s'.card : ℝ) + 1) ^ m) * (3 : ℝ) ^ Fintype.card ι := by ring
                  _ ≤ Km * ((s'.card : ℝ) + 1) ^ (m + 1) * (3 : ℝ) ^ Fintype.card ι := by
                      exact mul_le_mul_of_nonneg_right hinner_ineq hA_nonneg

/-- The `2 * m`-th moment of a sum over `s` of independent uniform signs in `{-1, 0, 1}`, with
coefficients bounded by `1`, is at most `K * s.card ^ m`, where `K` depends on `m` only. -/
theorem exists_sum_signType_pow_le (m : ℕ) :
    ∃ K : ℝ, ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (s : Finset ι) (a : ι → ℝ),
      (∀ i, |a i| ≤ 1) →
      ∑ ε : ι → SignType, (∑ i ∈ s, a i * (ε i : ℝ)) ^ (2 * m) ≤
        K * (s.card : ℝ) ^ m * 3 ^ Fintype.card ι :=
  exists_sum_signType_pow_le_aux m

end BrownianMap

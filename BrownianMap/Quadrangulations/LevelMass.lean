/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FirstHitLine
public import BrownianMap.Quadrangulations.SizeAverage

/-!
# Mass near all levels of one scale

For a free increment tree, `HasThinLevel` says that at scale `K` there is a level `-i δ K` with
`a ≤ i δ ≤ A` such that some label is below `-i δ K - η K` while only few vertices have a label
below `-(i - 1) δ K` and least label on their ancestral line in `[-(i + 1) δ K, -i δ K]`.
`exists_tsum_hasThinLevel_le` bounds the mass of these trees by `C δ ^ (1 / 4) / K ^ 2`, and
`exists_sum_hasThinLevel_numNodes_le` transfers this bound to uniform trees with `j` edges,
averaged over `j` between `k` and `2 k` at scale `k ^ (1 / 4)`.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap.IncrementTree

private theorem hitCount_pos_iff_not_allPos (T : IncrementTree) (x : ℕ) :
    1 ≤ T.hitCount x ↔ ¬ T.AllPos x := by
  induction T generalizing x with
  | nil =>
    cases x with
    | zero => simp [hitCount, AllPos]
    | succ x => simp [hitCount, allPos_nil]
  | node ε t s iht ihs =>
    cases x with
    | zero =>
      have h0 : ¬ AllPos (.node ε t s) 0 := by
        intro h
        have hmem : (0 : ℤ) ∈ vertexLabels (.node ε t s) 0 := self_mem_vertexLabels _ 0
        have := h 0 hmem
        omega
      simp [hitCount, h0]
    | succ x =>
      have hcast : ((((x : ℤ) + 1 + ε).toNat : ℕ) : ℤ) = ((x + 1 : ℕ) : ℤ) + ε := by
        have hnonneg : 0 ≤ (x : ℤ) + 1 + ε := by
          cases ε <;> simp <;> omega
        rw [Int.toNat_of_nonneg hnonneg]
        push_cast
        ring
      have h1 : 1 ≤ hitCount t ((x : ℤ) + 1 + ε).toNat ↔
          ¬ AllPos t (((x + 1 : ℕ) : ℤ) + ε) := by
        rw [iht ((x : ℤ) + 1 + ε).toNat, hcast]
      have h2 : 1 ≤ hitCount s (x + 1) ↔ ¬ AllPos s (((x + 1 : ℕ) : ℤ)) :=
        ihs (x + 1)
      have hab : 1 ≤ hitCount t ((x : ℤ) + 1 + ε).toNat + hitCount s (x + 1) ↔
          1 ≤ hitCount t ((x : ℤ) + 1 + ε).toNat ∨ 1 ≤ hitCount s (x + 1) := by omega
      rw [hitCount, hab, h1, h2, allPos_node, not_and_or]

private theorem allPos_add_natCast {T : IncrementTree} {x : ℤ} {n : ℕ} (h : T.AllPos x) :
    T.AllPos (x + (n : ℤ)) := by
  intro z hz
  rw [vertexLabels_add T x (n : ℤ)] at hz
  rcases Multiset.mem_map.mp hz with ⟨w, hw, rfl⟩
  have hwpos := h w hw
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  omega

private theorem not_allPos_of_label_le {T : IncrementTree} {i r s : ℕ} {δ η K : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hηK : 2 ≤ η * K)
    (hr : r = ⌈(i : ℝ) * δ * K⌉₊ + 1) (hs : s = ⌊η * K⌋₊ - 2)
    {y : ℤ} (hy : y ∈ T.vertexLabels 0)
    (hy' : (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) :
    ¬ T.AllPos ((r : ℤ) + (s : ℤ)) := by
  have hiδK_nonneg : 0 ≤ (i : ℝ) * δ * K :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg i) hδ) hK
  have hceil_lt : (⌈(i : ℝ) * δ * K⌉₊ : ℝ) < (i : ℝ) * δ * K + 1 :=
    Nat.ceil_lt_add_one hiδK_nonneg
  have hηK_nonneg : 0 ≤ η * K := le_trans (by norm_num) hηK
  have hfloor_le : (⌊η * K⌋₊ : ℝ) ≤ η * K := Nat.floor_le hηK_nonneg
  have hfloor_ge2 : 2 ≤ ⌊η * K⌋₊ := (Nat.le_floor_iff hηK_nonneg).mpr hηK
  have hs_cast : (s : ℝ) = (⌊η * K⌋₊ : ℝ) - 2 := by
    rw [hs, Nat.cast_sub hfloor_ge2]; norm_num
  have hr_cast : (r : ℝ) = (⌈(i : ℝ) * δ * K⌉₊ : ℝ) + 1 := by
    rw [hr]; norm_num
  have hrs_lt : (r : ℝ) + (s : ℝ) < ((i : ℝ) * δ + η) * K := by linarith
  have hy_rs : (y : ℝ) + (r : ℝ) + (s : ℝ) < 0 := by linarith
  have hy_rs_int : y + (r : ℤ) + (s : ℤ) ≤ 0 := by
    have hlt : y + (r : ℤ) + (s : ℤ) < 0 := by exact_mod_cast hy_rs
    omega
  have hmemr : y + (r : ℤ) ∈ T.vertexLabels (r : ℤ) := by
    have h := vertexLabels_add T 0 (r : ℤ)
    rw [zero_add] at h
    rw [h]
    exact Multiset.mem_map.mpr ⟨y, hy, rfl⟩
  have hmemrs : y + (r : ℤ) + (s : ℤ) ∈ T.vertexLabels ((r : ℤ) + (s : ℤ)) := by
    have h := vertexLabels_add T (r : ℤ) (s : ℤ)
    rw [h]
    exact Multiset.mem_map.mpr ⟨y + (r : ℤ), hmemr, rfl⟩
  intro hpos
  have hp := hpos _ hmemrs
  omega

private lemma lt_succ_floor_div {A δ : ℝ} (hδ : 0 < δ) {i : ℕ}
    (hi : (i : ℝ) * δ ≤ A) : i < ⌊A / δ⌋₊ + 1 := by
  have hA : 0 ≤ A := by
    have : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg i) hδ.le
    linarith
  have hdiv : 0 ≤ A / δ := div_nonneg hA hδ.le
  have hle : (i : ℝ) ≤ A / δ := by
    rw [le_div_iff₀ hδ]
    simpa [mul_comm] using hi
  have hle' : i ≤ ⌊A / δ⌋₊ := (Nat.le_floor_iff hdiv).mpr hle
  omega

private theorem exp_neg_le_two_div_sq {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 2 / y ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hy.le 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hexp : y ^ 2 / 2 ≤ Real.exp y := by linarith
  have hpos : 0 < y ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  calc (Real.exp y)⁻¹ ≤ (y ^ 2 / 2)⁻¹ := inv_anti₀ hpos hexp
    _ = 2 / y ^ 2 := by field_simp

private theorem exp_neg_rpow_le {c₁ δ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.exp (-(c₁ / 2 * δ ^ (-3 / 4 : ℝ))) ≤ (8 / c₁ ^ 2) * δ ^ (5 / 4 : ℝ) := by
  have hy : 0 < c₁ / 2 * δ ^ (-3 / 4 : ℝ) := by positivity
  have hstep := exp_neg_le_two_div_sq hy
  have hsq : (δ ^ (-3 / 4 : ℝ)) ^ 2 = δ ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hδ.le]
    norm_num
  have hneg : δ ^ (-3 / 2 : ℝ) = (δ ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg hδ.le]
  have hδ32 : δ ^ (3 / 2 : ℝ) ≤ δ ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have h1 : 2 / (c₁ / 2 * δ ^ (-3 / 4 : ℝ)) ^ 2 = (8 / c₁ ^ 2) * δ ^ (3 / 2 : ℝ) := by
    rw [mul_pow, hsq, hneg]
    field_simp [hc₁.ne']
    ring
  calc Real.exp (-(c₁ / 2 * δ ^ (-3 / 4 : ℝ)))
      ≤ 2 / (c₁ / 2 * δ ^ (-3 / 4 : ℝ)) ^ 2 := hstep
    _ = (8 / c₁ ^ 2) * δ ^ (3 / 2 : ℝ) := h1
    _ ≤ (8 / c₁ ^ 2) * δ ^ (5 / 4 : ℝ) := by gcongr

private noncomputable def thinLevelConst (a η c₁ : ℝ) : ℝ :=
  16 / (a ^ 2 * η ^ 2) + 16 / (c₁ ^ 2 * a ^ 2)

open scoped Classical in
private theorem tsum_thinLevel_fixed_i_le {a A η c₁ δ K : ℝ} {i : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : 0 < a) (hη : 0 < η) (hc₁ : 0 < c₁)
    (hδK : 8 ≤ δ * K) (hηK : 8 ≤ η * K)
    (hbound2 : ∀ x q N : ℕ, 1 ≤ x → 2 ≤ q →
      ∑' T : IncrementTree,
          (if N < T.hitCount x ∧ (T.nearZeroCount q x : ℝ) < c₁ * N * q ^ 2 then
            T.weight else 0) ≤
        ENNReal.ofReal (2 / x ^ 2 * Real.exp (-(c₁ * N / q ^ 2)))) :
    ∑' T : IncrementTree,
        (if a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
            (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
            (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
              (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
          then T.weight else 0) ≤
      ENNReal.ofReal (thinLevelConst a η c₁ * δ ^ (5 / 4 : ℝ) / K ^ 2) := by
  classical
  by_cases hqual : a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A
  · obtain ⟨hi_lo, hi_hi⟩ := hqual
    have hKpos : 0 < K := by
      by_contra hK
      have hKle : K ≤ 0 := le_of_not_gt hK
      have : δ * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le hKle
      linarith
    have hδKpos : 0 < δ * K := lt_of_lt_of_le (by norm_num) hδK
    have hηKpos : 0 < η * K := lt_of_lt_of_le (by norm_num) hηK
    let r : ℕ := ⌈(i : ℝ) * δ * K⌉₊ + 1
    let q : ℕ := ⌊δ * K⌋₊ - 3
    let s : ℕ := ⌊η * K⌋₊ - 2
    let N : ℕ := ⌊δ ^ (5 / 4 : ℝ) * K ^ 2⌋₊
    have hr1 : 1 ≤ r := by omega
    have hr_ge : a * K ≤ (r : ℝ) := by
      have hceil : (i : ℝ) * δ * K ≤ (⌈(i : ℝ) * δ * K⌉₊ : ℝ) := Nat.le_ceil _
      have h1 : a * K ≤ (i : ℝ) * δ * K := by
        have := mul_le_mul_of_nonneg_right hi_lo hKpos.le
        linarith
      have h2 : (⌈(i : ℝ) * δ * K⌉₊ : ℝ) ≤ (r : ℝ) := by
        rw [show r = ⌈(i : ℝ) * δ * K⌉₊ + 1 from rfl]
        push_cast
        linarith
      linarith
    have hfloor_ge8 : 8 ≤ ⌊δ * K⌋₊ := (Nat.le_floor_iff hδKpos.le).mpr hδK
    have hq2 : 2 ≤ q := by omega
    have hq_le : (q : ℝ) ≤ δ * K := by
      have h1 : q ≤ ⌊δ * K⌋₊ := Nat.sub_le _ _
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hδKpos.le)
    have hq_ge : δ * K / 2 ≤ (q : ℝ) := by
      have hfloor_gt : δ * K - 1 < (⌊δ * K⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hcast : (q : ℝ) = (⌊δ * K⌋₊ : ℝ) - 3 := by
        have h3 : 3 ≤ ⌊δ * K⌋₊ := by omega
        rw [show q = ⌊δ * K⌋₊ - 3 from rfl, Nat.cast_sub h3]
        norm_num
      linarith
    have hfloor_η8 : 8 ≤ ⌊η * K⌋₊ := (Nat.le_floor_iff hηKpos.le).mpr hηK
    have hs1 : 1 ≤ s := by omega
    have hs_ge : η * K / 2 ≤ (s : ℝ) := by
      have hfloor_gt : η * K - 1 < (⌊η * K⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hcast : (s : ℝ) = (⌊η * K⌋₊ : ℝ) - 2 := by
        have h2 : 2 ≤ ⌊η * K⌋₊ := by omega
        rw [show s = ⌊η * K⌋₊ - 2 from rfl, Nat.cast_sub h2]
        norm_num
      linarith
    have hK_ge : 8 / δ ≤ K := (div_le_iff₀ hδ).mpr (by simpa [mul_comm] using hδK)
    have hKsq : 64 / δ ^ 2 ≤ K ^ 2 := by
      have h1 : 0 ≤ 8 / δ := by positivity
      have h2 : (8 / δ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ h1 hK_ge 2
      have h3 : (8 / δ) ^ 2 = 64 / δ ^ 2 := by field_simp; ring
      linarith
    have hpow_neg : δ ^ (5 / 4 : ℝ) / δ ^ 2 = δ ^ (-3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_sub hδ]
      congr 1
      norm_num
    have hx_ge64 : 64 ≤ δ ^ (5 / 4 : ℝ) * K ^ 2 := by
      have h1 : 1 ≤ δ ^ (-3 / 4 : ℝ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by norm_num)
      calc (64 : ℝ) = 64 * 1 := by ring
        _ ≤ 64 * δ ^ (-3 / 4 : ℝ) := by gcongr
        _ = δ ^ (5 / 4 : ℝ) * (64 / δ ^ 2) := by
              rw [show δ ^ (5 / 4 : ℝ) * (64 / δ ^ 2) = 64 * (δ ^ (5 / 4 : ℝ) / δ ^ 2) by ring,
                hpow_neg]
        _ ≤ δ ^ (5 / 4 : ℝ) * K ^ 2 := by gcongr
    have hx_ge2 : 2 ≤ δ ^ (5 / 4 : ℝ) * K ^ 2 := by linarith
    have hN_ge : δ ^ (5 / 4 : ℝ) * K ^ 2 / 2 ≤ (N : ℝ) := by
      have hgt : δ ^ (5 / 4 : ℝ) * K ^ 2 - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hN_le : (N : ℝ) ≤ δ ^ (5 / 4 : ℝ) * K ^ 2 :=
      Nat.floor_le (by positivity)
    have hNq_prod : δ ^ (13 / 4 : ℝ) * K ^ 4 / 8 ≤ (N : ℝ) * (q : ℝ) ^ 2 := by
      have hqsq : (δ * K / 2) ^ 2 ≤ (q : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq_ge 2
      have hprod : (δ ^ (5 / 4 : ℝ) * K ^ 2 / 2) * (δ * K / 2) ^ 2 ≤
          (N : ℝ) * (q : ℝ) ^ 2 := by
        gcongr
      have hpow13 : δ ^ (5 / 4 : ℝ) * δ ^ 2 = δ ^ (13 / 4 : ℝ) := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]
        congr 1
        norm_num
      have hsimp : (δ ^ (5 / 4 : ℝ) * K ^ 2 / 2) * (δ * K / 2) ^ 2 =
          δ ^ (13 / 4 : ℝ) * K ^ 4 / 8 := by
        calc δ ^ (5 / 4 : ℝ) * K ^ 2 / 2 * (δ * K / 2) ^ 2
            = (δ ^ (5 / 4 : ℝ) * δ ^ 2) * (K ^ 2 * K ^ 2) / 8 := by ring
          _ = δ ^ (13 / 4 : ℝ) * K ^ 4 / 8 := by rw [hpow13]; ring
      linarith
    have hN_threshold : (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4 ≤
        c₁ * (N : ℝ) * (q : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hNq_prod hc₁.le
      calc (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
          = c₁ * (δ ^ (13 / 4 : ℝ) * K ^ 4 / 8) := by ring
        _ ≤ c₁ * ((N : ℝ) * (q : ℝ) ^ 2) := h
        _ = c₁ * (N : ℝ) * (q : ℝ) ^ 2 := by ring
    have hNq : δ ^ (-3 / 4 : ℝ) / 2 ≤ (N : ℝ) / (q : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)]
      have hqsq_le : (q : ℝ) ^ 2 ≤ (δ * K) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq_le 2
      have hpow_neg2 : δ ^ (-3 / 4 : ℝ) * δ ^ 2 = δ ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]
        congr 1
        norm_num
      calc δ ^ (-3 / 4 : ℝ) / 2 * (q : ℝ) ^ 2
          ≤ δ ^ (-3 / 4 : ℝ) / 2 * (δ * K) ^ 2 := by gcongr
        _ = (δ ^ (-3 / 4 : ℝ) * δ ^ 2) * K ^ 2 / 2 := by ring
        _ = δ ^ (5 / 4 : ℝ) * K ^ 2 / 2 := by rw [hpow_neg2]
        _ ≤ (N : ℝ) := hN_ge
    let C1 : ℝ := 16 / (a ^ 2 * η ^ 2)
    let C2 : ℝ := 16 / (c₁ ^ 2 * a ^ 2)
    have hfirst_bound : 4 * (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ) ^ 2) ≤
        C1 * (δ ^ (5 / 4 : ℝ) / K ^ 2) := by
      have hr_ge_pos : 0 < a * K := mul_pos ha hKpos
      have hs_ge_pos : 0 < η * K / 2 := by positivity
      have hr2 : (a * K) ^ 2 ≤ (r : ℝ) ^ 2 :=
        pow_le_pow_left₀ hr_ge_pos.le hr_ge 2
      have hs2 : (η * K / 2) ^ 2 ≤ (s : ℝ) ^ 2 :=
        pow_le_pow_left₀ hs_ge_pos.le hs_ge 2
      have hden_pos : 0 < (a * K) ^ 2 * (η * K / 2) ^ 2 := by positivity
      have hden_le : (a * K) ^ 2 * (η * K / 2) ^ 2 ≤ (r : ℝ) ^ 2 * (s : ℝ) ^ 2 :=
        mul_le_mul hr2 hs2 (by positivity) (by positivity)
      have hstep1 : 4 * (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ) ^ 2) ≤
          4 * (δ ^ (5 / 4 : ℝ) * K ^ 2) / ((r : ℝ) ^ 2 * (s : ℝ) ^ 2) := by
        gcongr
      have hstep2 : 4 * (δ ^ (5 / 4 : ℝ) * K ^ 2) / ((r : ℝ) ^ 2 * (s : ℝ) ^ 2) ≤
          4 * (δ ^ (5 / 4 : ℝ) * K ^ 2) / ((a * K) ^ 2 * (η * K / 2) ^ 2) := by
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hsimp : 4 * (δ ^ (5 / 4 : ℝ) * K ^ 2) / ((a * K) ^ 2 * (η * K / 2) ^ 2) =
          C1 * (δ ^ (5 / 4 : ℝ) / K ^ 2) := by
        rw [show C1 = 16 / (a ^ 2 * η ^ 2) from rfl]
        field_simp [ha.ne', hη.ne', hKpos.ne']
        ring
      linarith
    have h2r : 2 / (r : ℝ) ^ 2 ≤ 2 / (a * K) ^ 2 := by
      have hr_ge_pos : 0 < a * K := mul_pos ha hKpos
      have hr2 : (a * K) ^ 2 ≤ (r : ℝ) ^ 2 :=
        pow_le_pow_left₀ hr_ge_pos.le hr_ge 2
      calc 2 / (r : ℝ) ^ 2 = 2 * ((r : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ 2 * (((a * K) ^ 2)⁻¹) := by gcongr
        _ = 2 / (a * K) ^ 2 := by ring
    have harg : c₁ / 2 * δ ^ (-3 / 4 : ℝ) ≤ c₁ * (N : ℝ) / (q : ℝ) ^ 2 := by
      calc c₁ / 2 * δ ^ (-3 / 4 : ℝ) = c₁ * (δ ^ (-3 / 4 : ℝ) / 2) := by ring
        _ ≤ c₁ * ((N : ℝ) / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hNq hc₁.le
        _ = c₁ * (N : ℝ) / (q : ℝ) ^ 2 := by ring
    have hexp_le : Real.exp (-(c₁ * (N : ℝ) / (q : ℝ) ^ 2)) ≤
        Real.exp (-(c₁ / 2 * δ ^ (-3 / 4 : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_bound := exp_neg_rpow_le hc₁ hδ hδ1
    have hsecond_bound : 2 / (r : ℝ) ^ 2 * Real.exp (-(c₁ * (N : ℝ) / (q : ℝ) ^ 2)) ≤
        C2 * (δ ^ (5 / 4 : ℝ) / K ^ 2) := by
      have hprod : 2 / (r : ℝ) ^ 2 * Real.exp (-(c₁ * (N : ℝ) / (q : ℝ) ^ 2)) ≤
          2 / (a * K) ^ 2 * ((8 / c₁ ^ 2) * δ ^ (5 / 4 : ℝ)) :=
        mul_le_mul h2r (hexp_le.trans hexp_bound) (Real.exp_pos _).le (by positivity)
      have hsimp : 2 / (a * K) ^ 2 * ((8 / c₁ ^ 2) * δ ^ (5 / 4 : ℝ)) =
          C2 * (δ ^ (5 / 4 : ℝ) / K ^ 2) := by
        rw [show C2 = 16 / (c₁ ^ 2 * a ^ 2) from rfl]
        field_simp [ha.ne', hc₁.ne', hKpos.ne']
        ring
      linarith
    let E : IncrementTree → Prop := fun T =>
      (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
        (T.nearZeroCount q r : ℝ) < c₁ / 8 * δ ^ (13 / 4 : ℝ) * K ^ 4
    let B : IncrementTree → ℝ≥0∞ := fun T =>
      if 1 ≤ T.hitCount r ∧ T.hitCount r ≤ N ∧ ¬ T.AllPos (r + s) then T.weight else 0
    let D : IncrementTree → ℝ≥0∞ := fun T =>
      if N < T.hitCount r ∧ (T.nearZeroCount q r : ℝ) < c₁ * (N : ℝ) * (q : ℝ) ^ 2
        then T.weight else 0
    have hpoint : ∀ T : IncrementTree,
        (if a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
            (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
            (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
              (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
          then T.weight else 0) ≤ B T + D T := by
      intro T
      by_cases hE : E T
      · have hfull : a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
            (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
            (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
              (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4 :=
          ⟨hi_lo, hi_hi, hE.1, hE.2⟩
        rw [ite_eq_left hfull]
        obtain ⟨hlab, hnear⟩ := hE
        obtain ⟨y, hy, hy'⟩ := hlab
        have hnot_rs : ¬ T.AllPos ((r : ℤ) + (s : ℤ)) :=
          not_allPos_of_label_le hδ.le hKpos.le (by linarith) rfl rfl hy hy'
        have hnot_r : ¬ T.AllPos (r : ℤ) := by
          intro hpos
          exact hnot_rs (allPos_add_natCast hpos (n := s))
        have hhit : 1 ≤ T.hitCount r := (hitCount_pos_iff_not_allPos T r).mpr hnot_r
        have hnear' : (T.nearZeroCount q r : ℝ) < c₁ * (N : ℝ) * (q : ℝ) ^ 2 :=
          lt_of_lt_of_le hnear hN_threshold
        by_cases hle : T.hitCount r ≤ N
        · have hB : B T = T.weight := by
            rw [show B T = (if 1 ≤ T.hitCount r ∧ T.hitCount r ≤ N ∧
              ¬ T.AllPos (r + s) then T.weight else 0) from rfl]
            rw [ite_eq_left ⟨hhit, hle, hnot_rs⟩]
          rw [hB]
          exact le_add_right le_rfl
        · have hlt : N < T.hitCount r := Nat.lt_of_not_ge hle
          have hD : D T = T.weight := by
            rw [show D T = (if N < T.hitCount r ∧
              (T.nearZeroCount q r : ℝ) < c₁ * (N : ℝ) * (q : ℝ) ^ 2 then T.weight else 0) from rfl]
            rw [ite_eq_left ⟨hlt, hnear'⟩]
          rw [hD]
          exact le_add_left le_rfl
      · have hnotfull : ¬ (a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
            (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
            (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
              (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4) := by
          intro h; exact hE ⟨h.2.2.1, h.2.2.2⟩
        rw [ite_eq_right hnotfull]
        exact zero_le
    calc ∑' T : IncrementTree,
          (if a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
              (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
              (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
                (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
            then T.weight else 0)
        ≤ ∑' T : IncrementTree, (B T + D T) := ENNReal.tsum_le_tsum hpoint
      _ = (∑' T : IncrementTree, B T) + (∑' T : IncrementTree, D T) := ENNReal.tsum_add
      _ ≤ ENNReal.ofReal (4 * (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ) ^ 2)) +
            ENNReal.ofReal (2 / (r : ℝ) ^ 2 * Real.exp (-(c₁ * (N : ℝ) / (q : ℝ) ^ 2))) := by
            refine add_le_add ?_ ?_
            · exact tsum_hitCount_le_descent_le r s N hr1 hs1
            · exact hbound2 r q N hr1 hq2
      _ = ENNReal.ofReal (4 * (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ) ^ 2) +
            2 / (r : ℝ) ^ 2 * Real.exp (-(c₁ * (N : ℝ) / (q : ℝ) ^ 2))) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (C1 * (δ ^ (5 / 4 : ℝ) / K ^ 2) +
            C2 * (δ ^ (5 / 4 : ℝ) / K ^ 2)) := by
            apply ENNReal.ofReal_le_ofReal
            exact add_le_add hfirst_bound hsecond_bound
      _ = ENNReal.ofReal (thinLevelConst a η c₁ * δ ^ (5 / 4 : ℝ) / K ^ 2) := by
            congr 1
            rw [show C1 = 16 / (a ^ 2 * η ^ 2) from rfl,
                show C2 = 16 / (c₁ ^ 2 * a ^ 2) from rfl,
                show thinLevelConst a η c₁ = 16 / (a ^ 2 * η ^ 2) + 16 / (c₁ ^ 2 * a ^ 2) from rfl]
            ring
  · have hfalse : ∀ T : IncrementTree,
        ¬ (a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
            (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
            (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
              (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4) := by
      intro T h; exact hqual ⟨h.1, h.2.1⟩
    have hzero : (∑' T : IncrementTree,
          (if a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
              (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
              (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
                (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
            then T.weight else 0)) = 0 := by
      rw [ENNReal.tsum_eq_zero]
      intro T
      rw [ite_eq_right (hfalse T)]
    rw [hzero]
    exact zero_le

/-- At scale `K`, with labels read from the root label `0`: for some level `-i δ K` with
`a ≤ i δ ≤ A`, the tree has a label below this level by at least `η K`, although fewer than
`c δ ^ (13 / 4) K ^ 4` vertices have a label below `-(i - 1) δ K` and a least label on their
ancestral line in `[-(i + 1) δ K, -i δ K]`, up to rounding. -/
def HasThinLevel (a A η c δ K : ℝ) (T : IncrementTree) : Prop :=
  ∃ i : ℕ, a ≤ i * δ ∧ i * δ ≤ A ∧ (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -((i * δ + η) * K)) ∧
    (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈i * δ * K⌉₊ + 1) : ℝ) < c * δ ^ (13 / 4 : ℝ) * K ^ 4

open scoped Classical in
/-- **Mass near all levels of one scale.** For a universal `c`, the free trees with
`HasThinLevel a A η c δ K` have mass at most `C δ ^ (1 / 4) / K ^ 2` for `K` large. -/
theorem exists_tsum_hasThinLevel_le : ∃ c : ℝ, 0 < c ∧ ∀ a A η : ℝ, 0 < a → 0 < η →
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      ∑' T : IncrementTree, (if T.HasThinLevel a A η c δ K then T.weight else 0) ≤
        ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ) / K ^ 2) := by
  obtain ⟨c₁, hc₁, hbound2⟩ := exists_tsum_lt_hitCount_nearZeroCount_le
  refine ⟨c₁ / 8, by positivity, fun a A η ha hη => ?_⟩
  refine ⟨thinLevelConst a η c₁ * (|A| + 1),
    by unfold thinLevelConst; positivity, fun δ hδ hδ1 => ?_⟩
  refine ⟨max 1 (max (8 / δ) (8 / η)), fun K hK => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left 1 _).trans hK
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have h8δ : 8 / δ ≤ K :=
    (le_max_left (8 / δ) (8 / η)).trans ((le_max_right 1 (max (8 / δ) (8 / η))).trans hK)
  have h8η : 8 / η ≤ K :=
    (le_max_right (8 / δ) (8 / η)).trans ((le_max_right 1 (max (8 / δ) (8 / η))).trans hK)
  have hδK : 8 ≤ δ * K := by
    have h1 : δ * (8 / δ) ≤ δ * K := mul_le_mul_of_nonneg_left h8δ hδ.le
    have h2 : δ * (8 / δ) = 8 := by field_simp
    linarith
  have hηK : 8 ≤ η * K := by
    have h1 : η * (8 / η) ≤ η * K := mul_le_mul_of_nonneg_left h8η hη.le
    have h2 : η * (8 / η) = 8 := by field_simp
    linarith
  let I : ℕ := ⌊A / δ⌋₊ + 1
  have hpoint : ∀ T : IncrementTree,
      (if T.HasThinLevel a A η (c₁ / 8) δ K then T.weight else 0) ≤
        ∑ i ∈ Finset.range I,
          (if a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
              (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
              (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
                (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
            then T.weight else 0) := by
    intro T
    by_cases h : T.HasThinLevel a A η (c₁ / 8) δ K
    · rw [ite_eq_left h]
      obtain ⟨i, hi_lo, hi_hi, hlab, hnear⟩ := h
      have hiI : i ∈ Finset.range I := Finset.mem_range.mpr (lt_succ_floor_div hδ hi_hi)
      have hterm : (if a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
              (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
              (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
                (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
            then T.weight else 0) = T.weight := ite_eq_left ⟨hi_lo, hi_hi, hlab, hnear⟩
      calc T.weight = (if a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
              (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
              (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
                (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
            then T.weight else 0) := hterm.symm
        _ ≤ ∑ j ∈ Finset.range I,
              (if a ≤ (j : ℝ) * δ ∧ (j : ℝ) * δ ≤ A ∧
                  (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((j : ℝ) * δ + η) * K)) ∧
                  (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(j : ℝ) * δ * K⌉₊ + 1) : ℝ) <
                    (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
                then T.weight else 0) :=
            Finset.single_le_sum (s := Finset.range I)
              (f := fun (j : ℕ) => if a ≤ (j : ℝ) * δ ∧ (j : ℝ) * δ ≤ A ∧
                  (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((j : ℝ) * δ + η) * K)) ∧
                  (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(j : ℝ) * δ * K⌉₊ + 1) : ℝ) <
                    (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
                then T.weight else 0) (fun _ _ => zero_le) hiI
    · rw [ite_eq_right h]
      exact zero_le
  have hI_le : (I : ℝ) ≤ (|A| + 1) / δ := by
    by_cases hA : 0 ≤ A
    · have hfloor_le : (⌊A / δ⌋₊ : ℝ) ≤ A / δ := Nat.floor_le (div_nonneg hA hδ.le)
      have hI_eq : (I : ℝ) = (⌊A / δ⌋₊ : ℝ) + 1 := by
        rw [show I = ⌊A / δ⌋₊ + 1 from rfl]
        push_cast
        ring
      have hA_le : A / δ ≤ |A| / δ := div_le_div_of_nonneg_right (le_abs_self A) hδ.le
      have h1 : (1 : ℝ) ≤ 1 / δ := by
        rw [le_div_iff₀ hδ]
        linarith [hδ1]
      have hA1 : A / δ + 1 ≤ (|A| + 1) / δ := by
        calc A / δ + 1 ≤ |A| / δ + 1 := by gcongr
          _ ≤ |A| / δ + 1 / δ := by gcongr
          _ = (|A| + 1) / δ := by rw [← add_div]
      linarith
    · have hAneg : A < 0 := lt_of_not_ge hA
      have hfloor0 : ⌊A / δ⌋₊ = 0 := by
        apply Nat.floor_of_nonpos
        exact div_nonpos_of_nonpos_of_nonneg hAneg.le hδ.le
      have hI1 : I = 1 := by simp [I, hfloor0]
      rw [hI1]
      norm_num
      rw [le_div_iff₀ hδ]
      linarith [hδ1, abs_nonneg A]
  have hI_enn_le : (I : ℝ≥0∞) ≤ ENNReal.ofReal ((|A| + 1) / δ) := by
    rw [← ENNReal.ofReal_natCast I]
    exact ENNReal.ofReal_le_ofReal hI_le
  have hsum1 : ∑' T : IncrementTree,
        (if T.HasThinLevel a A η (c₁ / 8) δ K then T.weight else 0)
      ≤ ∑' T : IncrementTree,
          ∑ i ∈ Finset.range I,
            (if a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
                (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
                (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
                  (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
              then T.weight else 0) := ENNReal.tsum_le_tsum hpoint
  have hbound_i : ∀ i ∈ Finset.range I,
      (∑' T : IncrementTree,
        (if a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
            (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
            (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
              (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
          then T.weight else 0))
      ≤ ENNReal.ofReal (thinLevelConst a η c₁ * δ ^ (5 / 4 : ℝ) / K ^ 2) :=
    fun i _ => tsum_thinLevel_fixed_i_le hδ hδ1 ha hη hc₁ hδK hηK hbound2
  have hreal : ((|A| + 1) / δ) * (thinLevelConst a η c₁ * δ ^ (5 / 4 : ℝ) / K ^ 2) =
      thinLevelConst a η c₁ * (|A| + 1) * δ ^ (1 / 4 : ℝ) / K ^ 2 := by
    have hδpow' : δ ^ (5 / 4 : ℝ) = δ * δ ^ (1 / 4 : ℝ) := by
      calc δ ^ (5 / 4 : ℝ) = δ ^ ((1 / 4 : ℝ) + 1) := by congr 1; norm_num
        _ = δ ^ (1 / 4 : ℝ) * δ := by rw [Real.rpow_add hδ, Real.rpow_one]
        _ = δ * δ ^ (1 / 4 : ℝ) := by ring
    rw [hδpow']
    field_simp [hδ.ne', hKpos.ne']
  calc ∑' T : IncrementTree,
        (if T.HasThinLevel a A η (c₁ / 8) δ K then T.weight else 0)
      ≤ ∑' T : IncrementTree,
          ∑ i ∈ Finset.range I,
            (if a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
                (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
                (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
                  (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
              then T.weight else 0) := hsum1
    _ = ∑ i ∈ Finset.range I, ∑' T : IncrementTree,
            (if a ≤ (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ A ∧
                (∃ y ∈ T.vertexLabels 0, (y : ℝ) ≤ -(((i : ℝ) * δ + η) * K)) ∧
                (T.nearZeroCount (⌊δ * K⌋₊ - 3) (⌈(i : ℝ) * δ * K⌉₊ + 1) : ℝ) <
                  (c₁ / 8) * δ ^ (13 / 4 : ℝ) * K ^ 4
              then T.weight else 0) := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ ∑ i ∈ Finset.range I,
          ENNReal.ofReal (thinLevelConst a η c₁ * δ ^ (5 / 4 : ℝ) / K ^ 2) :=
        Finset.sum_le_sum hbound_i
    _ = (I : ℝ≥0∞) * ENNReal.ofReal (thinLevelConst a η c₁ * δ ^ (5 / 4 : ℝ) / K ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((|A| + 1) / δ) *
          ENNReal.ofReal (thinLevelConst a η c₁ * δ ^ (5 / 4 : ℝ) / K ^ 2) := by
        gcongr
    _ = ENNReal.ofReal (thinLevelConst a η c₁ * (|A| + 1) * δ ^ (1 / 4 : ℝ) / K ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact congrArg ENNReal.ofReal hreal

open scoped Classical in
/-- The same for uniform trees with `j` edges, on average over `j` between `k` and `2 k`, at
the scale `k ^ (1 / 4)`. -/
theorem exists_sum_hasThinLevel_numNodes_le : ∃ c : ℝ, 0 < c ∧
    ∀ a A η : ℝ, 0 < a → 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∑ j ∈ Finset.Icc k (2 * k),
        (∑' T : IncrementTree,
            if T.numNodes = j ∧ T.HasThinLevel a A η c δ ((k : ℝ) ^ (1 / 4 : ℝ)) then
              T.weight else 0) /
          (∑' T : IncrementTree, if T.numNodes = j then T.weight else 0) ≤
        ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ) * k) := by
  obtain ⟨c, hc, hmain⟩ := exists_tsum_hasThinLevel_le
  refine ⟨c, hc, fun a A η ha hη => ?_⟩
  obtain ⟨C₀, hC₀, hbound⟩ := hmain a A η ha hη
  refine ⟨8 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₀, by positivity, fun δ hδ hδ1 => ?_⟩
  obtain ⟨K₀, hKbound⟩ := hbound δ hδ hδ1
  refine ⟨max 1 (⌊K₀ ^ 4⌋₊ + 1), fun k hk => ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hkK : K₀ ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
    have hk_pow : K₀ ^ 4 ≤ (k : ℝ) := by
      have hfloor : (⌊K₀ ^ 4⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
        have hle : ⌊K₀ ^ 4⌋₊ + 1 ≤ k := (le_max_right 1 _).trans hk
        exact_mod_cast hle
      have hlt : K₀ ^ 4 < (⌊K₀ ^ 4⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    by_cases hK0 : 0 ≤ K₀
    · have hpow : (K₀ ^ 4 : ℝ) ^ (1 / 4 : ℝ) = K₀ := by
        rw [← Real.rpow_natCast K₀ 4, ← Real.rpow_mul hK0]
        norm_num
      calc K₀ = (K₀ ^ 4 : ℝ) ^ (1 / 4 : ℝ) := hpow.symm
        _ ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hk_pow (by norm_num)
    · have hK0neg : K₀ < 0 := lt_of_not_ge hK0
      exact (le_of_lt hK0neg).trans (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  let K : ℝ := (k : ℝ) ^ (1 / 4 : ℝ)
  let F : IncrementTree → ℝ≥0∞ := fun T =>
    if T.HasThinLevel a A η c δ K then 1 else 0
  have hsum_le := sum_mean_numNodes_le k hk1 F
  have hnum : ∀ j : ℕ,
      (∑' T : IncrementTree,
          if T.numNodes = j ∧ T.HasThinLevel a A η c δ K then T.weight else 0)
        = (∑' T : IncrementTree,
          if T.numNodes = j then T.weight * F T else 0) := by
    intro j
    apply tsum_congr
    intro T
    by_cases hj : T.numNodes = j <;> by_cases hH : T.HasThinLevel a A η c δ K <;>
      simp [F, hj, hH]
  have hFsum : (∑' T : IncrementTree, T.weight * F T)
      = (∑' T : IncrementTree,
          if T.HasThinLevel a A η c δ K then T.weight else 0) := by
    apply tsum_congr
    intro T
    by_cases hH : T.HasThinLevel a A η c δ K <;> simp [F, hH]
  have hmainK := hKbound K hkK
  have hK2 : K ^ 2 = (k : ℝ) ^ (1 / 2 : ℝ) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [show K = (k : ℝ) ^ (1 / 4 : ℝ) from rfl]
    rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hk0]
    norm_num
  have hpow_k : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by
    calc (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) ^ ((1 : ℝ) + 1 / 2) := by congr 1; norm_num
      _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_add hkpos]
      _ = (k : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
  have hpow2k : (2 * (k : ℝ)) ^ (3 / 2 : ℝ) =
      (2 : ℝ) ^ (3 / 2 : ℝ) * ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg k), hpow_k]
    ring
  have hfinal_real : 8 * (2 * (k : ℝ)) ^ (3 / 2 : ℝ) * (C₀ * δ ^ (1 / 4 : ℝ) / K ^ 2)
      = (8 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₀) * δ ^ (1 / 4 : ℝ) * (k : ℝ) := by
    have hk12 : (k : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hkpos _).ne'
    rw [hK2, hpow2k]
    field_simp [hk12]
  calc ∑ j ∈ Finset.Icc k (2 * k),
        (∑' T : IncrementTree,
            if T.numNodes = j ∧ T.HasThinLevel a A η c δ ((k : ℝ) ^ (1 / 4 : ℝ)) then
              T.weight else 0) /
          (∑' T : IncrementTree, if T.numNodes = j then T.weight else 0)
      = ∑ j ∈ Finset.Icc k (2 * k),
        (∑' T : IncrementTree, if T.numNodes = j then T.weight * F T else 0) /
          (∑' T : IncrementTree, if T.numNodes = j then T.weight else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hnum j]
    _ ≤ ENNReal.ofReal (8 * (2 * k : ℝ) ^ (3 / 2 : ℝ)) *
          ∑' T : IncrementTree, T.weight * F T := hsum_le
    _ = ENNReal.ofReal (8 * (2 * k : ℝ) ^ (3 / 2 : ℝ)) *
          ∑' T : IncrementTree,
            if T.HasThinLevel a A η c δ K then T.weight else 0 := by rw [hFsum]
    _ ≤ ENNReal.ofReal (8 * (2 * k : ℝ) ^ (3 / 2 : ℝ)) *
          ENNReal.ofReal (C₀ * δ ^ (1 / 4 : ℝ) / K ^ 2) :=
        mul_le_mul_right hmainK _
    _ = ENNReal.ofReal (8 * (2 * k : ℝ) ^ (3 / 2 : ℝ) *
          (C₀ * δ ^ (1 / 4 : ℝ) / K ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((8 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₀) * δ ^ (1 / 4 : ℝ) * k) := by
        exact congrArg ENNReal.ofReal hfinal_real

end BrownianMap.IncrementTree

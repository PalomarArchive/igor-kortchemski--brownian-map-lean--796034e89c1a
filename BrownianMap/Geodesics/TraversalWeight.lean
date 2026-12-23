/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.GoodBlocks
public import BrownianMap.Quadrangulations.BlockChain
public import BrownianMap.Quadrangulations.GoodBlock
public import BrownianMap.Quadrangulations.TwoGrafts

/-!
# The weight of slices with the traversal property

From lower bounds on the weight of good blocks and on the weight of grafted chains of blocks, we
prove a lower bound of order `1 / R ^ 2` for the weight of the trees whose slice has the traversal
property from both sides, uniformly in the error parameter `δ`.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace BrownianMap

private lemma isDepth_unique {V : Type*} {c : ℕ → V} {ℓ : V → ℤ} {μ₁ μ₂ : ℕ}
    (h₁ : IsDepth c ℓ μ₁) (h₂ : IsDepth c ℓ μ₂) : μ₁ = μ₂ := by
  have hle₁ : ℓ (c 0) - (μ₁ : ℤ) ≤ ℓ (c 0) - (μ₂ : ℤ) := h₁.2 h₂.1
  have hle₂ : ℓ (c 0) - (μ₂ : ℤ) ≤ ℓ (c 0) - (μ₁ : ℤ) := h₂.2 h₁.1
  have heq : (μ₁ : ℤ) = (μ₂ : ℤ) := by omega
  exact_mod_cast heq

private lemma nat_le_of_le_add_ceil {a b : ℕ} {x : ℝ} (h : (a : ℝ) ≤ (b : ℝ) + x) :
    a ≤ b + ⌈x⌉₊ := by
  have hx : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have h' : (a : ℝ) ≤ ((b + ⌈x⌉₊ : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h'

private lemma int_abs_le_natFloor {z : ℤ} {x : ℝ} (h : |(z : ℝ)| ≤ x) :
    |z| ≤ (⌊x⌋₊ : ℤ) := by
  have habs : 0 ≤ |z| := abs_nonneg z
  have hcast : ((|z|.toNat : ℕ) : ℝ) ≤ x := by
    have h1 : ((|z|.toNat : ℕ) : ℤ) = |z| := Int.toNat_of_nonneg habs
    have h2 : ((|z|.toNat : ℕ) : ℝ) = ((|z| : ℤ) : ℝ) := by exact_mod_cast h1
    rw [h2]
    simpa using h
  have hle : |z|.toNat ≤ ⌊x⌋₊ := Nat.le_floor hcast
  have h1 : ((|z|.toNat : ℕ) : ℤ) ≤ (⌊x⌋₊ : ℤ) := by exact_mod_cast hle
  rwa [Int.toNat_of_nonneg habs] at h1

private lemma ennreal_tsum_finset_sum {α β : Type*} (s : Finset α)
    (f : α → β → ℝ≥0∞) :
    (∑' b, ∑ a ∈ s, f a b) = ∑ a ∈ s, ∑' b, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [ENNReal.tsum_add, ih]

private lemma IsGoodBlock.mono_c₂ {q c₁ c₂ c₂' c₃ η δ κ d w R : ℝ} {J : IncrementTree}
    (h : IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J) (hc₂' : c₂' ≤ c₂) (hR : 0 ≤ R) :
    IsGoodBlock q c₁ c₂' c₃ η δ κ d w R J := by
  rcases h with ⟨hp, hle, hnum, hheight, μ, hμd, hμw, hL, hRc, hG⟩
  have hC₂ : ⌈c₂' * R⌉₊ ≤ ⌈c₂ * R⌉₊ := by
    have hmul : c₂' * R ≤ c₂ * R := mul_le_mul_of_nonneg_right hc₂' hR
    have hceil : c₂' * R ≤ (⌈c₂ * R⌉₊ : ℝ) := hmul.trans (Nat.le_ceil (c₂ * R))
    exact Nat.ceil_le.mpr hceil
  refine ⟨hp, hle, hnum, hheight, μ, hμd, hμw, ?_, ?_, hG⟩
  · refine ⟨?_, ?_⟩
    · intro y i hy hQi hiB
      exact hL.dist_add_le y i hy hQi hiB
    · intro i' i hi' hi'B hQi hiB
      have := hL.add_le_dist i' i hi' hi'B hQi hiB
      omega
  · refine ⟨?_, ?_⟩
    · intro y i hy hQi hiB
      exact hRc.dist_add_le y i hy hQi hiB
    · intro i' i hi' hi'B hQi hiB
      have := hRc.add_le_dist i' i hi' hi'B hQi hiB
      omega

private lemma exists_window_of_mem {L U step x : ℝ} {W : ℕ}
    (hstep : 0 < step) (hW1 : 1 ≤ W) (hU : U ≤ L + (W : ℝ) * step)
    (hxL : L ≤ x) (hxU : x ≤ U) :
    ∃ j < W, L + (j : ℝ) * step ≤ x ∧
      x ≤ min (L + ((j + 1 : ℕ) : ℝ) * step) U := by
  classical
  let q : ℝ := (x - L) / step
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hstep.le
  let j : ℕ := min ⌊q⌋₊ (W - 1)
  have hjW : j < W := by
    have h1 : j ≤ W - 1 := min_le_right _ _
    have hWpos : 0 < W := by omega
    omega
  have hjq : (j : ℝ) ≤ q := by
    have hjfl : (j : ℝ) ≤ (⌊q⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
    exact hjfl.trans (Nat.floor_le hq0)
  have hlow : L + (j : ℝ) * step ≤ x := by
    have hqeq : q * step = x - L := by
      dsimp [q]
      field_simp [hstep.ne']
    have : (j : ℝ) * step ≤ x - L := by
      have hh := mul_le_mul_of_nonneg_right hjq hstep.le
      rwa [hqeq] at hh
    linarith
  refine ⟨j, hjW, hlow, ?_⟩
  apply le_min
  · by_cases hfl : ⌊q⌋₊ < W - 1
    · have hj_eq : j = ⌊q⌋₊ := min_eq_left (le_of_lt hfl)
      have hqlt : q < (j : ℝ) + 1 := by
        have h := Nat.lt_floor_add_one q
        rw [← hj_eq] at h
        exact h
      have hxlt : x < L + ((j : ℝ) + 1) * step := by
        have hqeq : q * step = x - L := by
          dsimp [q]
          field_simp [hstep.ne']
        have hh := mul_lt_mul_of_pos_right hqlt hstep
        rw [hqeq] at hh
        linarith
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
    · have hge : W - 1 ≤ ⌊q⌋₊ := le_of_not_gt hfl
      have hj_eq : j = W - 1 := min_eq_right hge
      have hcast : ((j + 1 : ℕ) : ℝ) = (W : ℝ) := by
        rw [hj_eq]
        have h : W - 1 + 1 = W := by omega
        exact_mod_cast h
      rw [hcast]
      linarith
  · exact hxU

example {s : Finset ℕ} (a : ℕ → ℝ≥0∞) {b : ℝ≥0∞} (hne : s.Nonempty)
    (h : (s.card : ℝ≥0∞) * b ≤ ∑ j ∈ s, a j) : ∃ j ∈ s, b ≤ a j := by
  have h' : ∑ _j ∈ s, b ≤ ∑ j ∈ s, a j := by
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  exact ENNReal.exists_le_of_sum_le hne h'

open IncrementTree

private theorem exists_chain_bound (κ C θ g : ℝ) (hκ : 0 < κ) (hC : 0 < C) (hθ : 0 < θ)
    (hg : 0 < g) :
    ∀ k : ℕ, 1 ≤ k → ∃ Ck gk : ℝ, 0 < gk ∧ 0 < Ck ∧ C ≤ Ck ∧
      ∀ᶠ R : ℝ in atTop, ∀ S : Set IncrementTree,
        (∀ J ∈ S, J.IsPlanted ∧ κ * R ^ 4 ≤ J.numNodes ∧
          (J.numNodes : ℝ) ≤ C * R ^ 4 ∧
          ∀ i, ((J.contourHeights 0).getD i 0 : ℝ) ≤ C * R ^ 2) →
        ENNReal.ofReal (g / R ^ 2) ≤ ∑' J, S.indicator IncrementTree.weight J →
        ENNReal.ofReal (gk / R ^ 2) ≤
          ∑' T, {T | T.IsPlanted ∧ κ * R ^ 4 ≤ T.numNodes ∧
            (T.numNodes : ℝ) ≤ Ck * R ^ 4 ∧
            (∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ Ck * R ^ 2) ∧
            IsBlockChain S k ((k - 1) * ⌊θ * R⌋₊) T}.indicator IncrementTree.weight T := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro _
      refine ⟨C, g, hg, hC, le_rfl, ?_⟩
      refine Filter.Eventually.of_forall ?_
      intro R S hS hSweight
      let A : Set IncrementTree := {T | T.IsPlanted ∧ κ * R ^ 4 ≤ T.numNodes ∧
        (T.numNodes : ℝ) ≤ C * R ^ 4 ∧
        (∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ C * R ^ 2) ∧
        IsBlockChain S 1 ((1 - 1) * ⌊θ * R⌋₊) T}
      have hsub : S ⊆ A := by
        intro J hJ
        rcases hS J hJ with ⟨hp, hle, hnum, hheight⟩
        exact ⟨hp, hle, hnum, hheight, by simpa using isBlockChain_one hJ⟩
      calc
        ENNReal.ofReal (g / R ^ 2) ≤ ∑' J, S.indicator IncrementTree.weight J := hSweight
        _ ≤ ∑' T, A.indicator IncrementTree.weight T := by
          apply ENNReal.tsum_le_tsum
          intro T
          by_cases hT : T ∈ S
          · rw [Set.indicator_of_mem hT, Set.indicator_of_mem (hsub hT)]
          · rw [Set.indicator_of_notMem hT]
            exact bot_le
    | succ j =>
      intro _
      obtain ⟨Cj, gj, hgj, hCj, hCjC, hEv⟩ := ih (by omega)
      obtain ⟨C', g', hC', hg', hggEv⟩ :=
        exists_le_tsum_graft_graft (κ := κ) (C := Cj) (θ := θ) (g := min gj g)
          hκ hCj hθ (lt_min hgj hg)
      refine ⟨max C' C, g', hg', lt_of_lt_of_le hC' (le_max_left _ _), le_max_right _ _, ?_⟩
      filter_upwards [hEv, hggEv, eventually_ge_atTop (1 : ℝ)] with R hEvR hggR hR1
      intro S hS hSweight
      let A : Set IncrementTree := {T | T.IsPlanted ∧ κ * R ^ 4 ≤ T.numNodes ∧
        (T.numNodes : ℝ) ≤ Cj * R ^ 4 ∧
        (∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ Cj * R ^ 2) ∧
        IsBlockChain S (j + 1) (((j + 1) - 1) * ⌊θ * R⌋₊) T}
      have hAprops : ∀ T ∈ A, T.IsPlanted ∧ κ * R ^ 4 ≤ T.numNodes ∧
          (T.numNodes : ℝ) ≤ Cj * R ^ 4 ∧
          ∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ Cj * R ^ 2 := by
        intro T hT
        exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩
      have hAweight : ENNReal.ofReal (min gj g / R ^ 2) ≤
          ∑' J, A.indicator IncrementTree.weight J := by
        have h := hEvR S hS hSweight
        change ENNReal.ofReal (gj / R ^ 2) ≤
          ∑' J, A.indicator IncrementTree.weight J at h
        refine le_trans ?_ h
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg R))
      have hSmweight : ENNReal.ofReal (min gj g / R ^ 2) ≤
          ∑' J, S.indicator IncrementTree.weight J := by
        refine le_trans ?_ hSweight
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg R))
      have hP : ∀ J ∈ A ∪ S, J.IsPlanted ∧ κ * R ^ 4 ≤ J.numNodes ∧
          (J.numNodes : ℝ) ≤ Cj * R ^ 4 ∧
          ∀ i, ((J.contourHeights 0).getD i 0 : ℝ) ≤ Cj * R ^ 2 := by
        intro J hJ
        rcases hJ with hJA | hJS
        · exact hAprops J hJA
        · rcases hS J hJS with ⟨hp, hle, hnum, hheight⟩
          refine ⟨hp, hle, ?_, ?_⟩
          · exact hnum.trans (mul_le_mul_of_nonneg_right hCjC (by positivity))
          · intro i
            exact (hheight i).trans (mul_le_mul_of_nonneg_right hCjC (by positivity))
      have hEweight := hggR A S hP hAweight hSmweight
      let E : Set IncrementTree := {T | (∃ (T₀ : IncrementTree) (p₁ p₂ : ℕ), ∃ J₁ ∈ A,
          ∃ J₂ ∈ S, p₁ ≤ p₂ ∧ p₂ ≤ 2 * T₀.numNodes ∧
          (∀ i, |((T₀.contourLabels 0).getD i 0 : ℝ)| ≤ θ * R) ∧
          T = .node 0 (graft (graft T₀ p₁ J₁) (p₂ + 2 * J₁.numNodes) J₂) .nil) ∧
        κ * R ^ 4 ≤ T.numNodes ∧ (T.numNodes : ℝ) ≤ C' * R ^ 4 ∧
        ∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ C' * R ^ 2}
      change ENNReal.ofReal (g' / R ^ 2) ≤
        ∑' T, E.indicator IncrementTree.weight T at hEweight
      let B : Set IncrementTree := {T | T.IsPlanted ∧ κ * R ^ 4 ≤ T.numNodes ∧
        (T.numNodes : ℝ) ≤ (max C' C) * R ^ 4 ∧
        (∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ (max C' C) * R ^ 2) ∧
        IsBlockChain S (j + 1 + 1) (((j + 1 + 1) - 1) * ⌊θ * R⌋₊) T}
      have hEB : E ⊆ B := by
        intro T hT
        rcases hT with ⟨⟨T₀, p₁, p₂, J₁, hJ₁A, J₂, hJ₂S, hp12, hp2, hlab, hTeq⟩,
          hTnum, hTnumle, hTheight⟩
        have hplant : T.IsPlanted := ⟨0, _, hTeq⟩
        have hchainJ : IsBlockChain S (j + 1) (((j + 1) - 1) * ⌊θ * R⌋₊) J₁ :=
          hJ₁A.2.2.2.2
        have hy : ∀ i, |(T₀.contourLabels 0).getD i 0| ≤ (⌊θ * R⌋₊ : ℤ) := by
          intro i
          exact int_abs_le_natFloor (hlab i)
        have hnode := hchainJ.node_graft_graft hJ₂S hp12 hp2 hy
        have hx2 : j * ⌊θ * R⌋₊ + ⌊θ * R⌋₊ = (j + 1) * ⌊θ * R⌋₊ := by
          rw [Nat.add_mul, one_mul]
        refine ⟨hplant, hTnum, ?_, ?_, ?_⟩
        · exact hTnumle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · intro i
          exact (hTheight i).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · rw [hTeq]
          have hnode' : IsBlockChain S (j + 1 + 1) ((j + 1) * ⌊θ * R⌋₊)
              (.node 0 (graft (graft T₀ p₁ J₁) (p₂ + 2 * J₁.numNodes) J₂) .nil) := by
            simpa [hx2] using hnode
          have hsub : j + 1 + 1 - 1 = j + 1 := by omega
          simpa [hsub] using hnode'
      calc
        ENNReal.ofReal (g' / R ^ 2) ≤ ∑' T, E.indicator IncrementTree.weight T := hEweight
        _ ≤ ∑' T, B.indicator IncrementTree.weight T := by
          apply ENNReal.tsum_le_tsum
          intro T
          by_cases hT : T ∈ E
          · rw [Set.indicator_of_mem hT, Set.indicator_of_mem (hEB hT)]
          · rw [Set.indicator_of_notMem hT]
            exact bot_le

private theorem exists_le_tsum_isTraversal_aux
    (hblocks : ∀ {q d w : ℝ} (_ : 0 < q) (_ : 10 * q < d) (_ : 0 < w),
      ∃ κ c₁ c₂ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ η : ℝ, 0 < η →
        ∃ c₃ g : ℝ, 0 < c₃ ∧ 0 < g ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop,
          ENNReal.ofReal (g / R ^ 2) ≤
            ∑' J : IncrementTree,
              {J | IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J}.indicator IncrementTree.weight J)
    {q d w : ℝ} (hq : 0 < q) (hd : 20 * q ≤ d) (hw : 0 < w) :
    ∃ g : ℝ, 0 < g ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop,
      ENNReal.ofReal (g / R ^ 2) ≤
        ∑' J : IncrementTree,
          {J | ∃ μ : ℕ, IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
            |(μ : ℝ) - d * R| ≤ w * R ∧
            IsRightTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
              ⌈q * R⌉₊ ⌊3 * q * R⌋₊ ⌈δ * R⌉₊ ∧
            IsLeftTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
              ⌈q * R⌉₊ ⌊3 * q * R⌋₊ ⌈δ * R⌉₊}.indicator IncrementTree.weight J := by
  classical
  -- Constants independent of `δ`.
  let q₀ : ℝ := 9 * q / 10
  let w₀ : ℝ := min w q / 2
  have hq₀ : 0 < q₀ := by dsimp [q₀]; linarith
  have hd₀ : 10 * q₀ < d := by dsimp [q₀]; linarith
  have hw₀ : 0 < w₀ := by dsimp [w₀]; positivity
  obtain ⟨κ, c₁, c₂, hκ, hc₁, hc₂, hblocks'⟩ := hblocks hq₀ hd₀ hw₀
  let c₂' : ℝ := min c₂ (q / 2)
  have hc₂' : 0 < c₂' := lt_min hc₂ (by linarith)
  let η₀ : ℝ := min (min (c₁ / 2) w) (min (c₂' / 4) (q / 5))
  have hη₀ : 0 < η₀ := by
    dsimp [η₀]
    exact lt_min (lt_min (by linarith) hw) (lt_min (by linarith) (by linarith))
  have hη₀_le_c₁ : η₀ ≤ c₁ / 2 := by
    dsimp [η₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hη₀_le_w : η₀ ≤ w := by
    dsimp [η₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hη₀_le_c₂' : η₀ ≤ c₂' / 4 := by
    dsimp [η₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hη₀_le_q5 : η₀ ≤ q / 5 := by
    dsimp [η₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hw₀_le_w : w₀ ≤ w / 2 := by
    dsimp [w₀]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hw₀_le_q : w₀ ≤ q / 2 := by
    dsimp [w₀]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let η : ℝ := η₀ / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨c₃, g, hc₃, hg, hgood⟩ := hblocks' η hη
  -- Number of gates and width of a window.
  let n : ℕ := ⌈8 * q / c₃⌉₊ + 2
  have hn2 : 2 ≤ n := by dsimp [n]; omega
  have hn_c₃ : 8 * q ≤ ((n - 1 : ℕ) : ℝ) * c₃ := by
    have hceil : 8 * q / c₃ ≤ (⌈8 * q / c₃⌉₊ : ℝ) := Nat.le_ceil _
    have hn1 : (⌈8 * q / c₃⌉₊ : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by
      dsimp [n]
      push_cast
      linarith
    have hle : 8 * q / c₃ ≤ ((n - 1 : ℕ) : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle hc₃.le
    have hcancel : 8 * q / c₃ * c₃ = 8 * q := by
      field_simp [hc₃.ne']
    rwa [hcancel] at hmul
  let θ : ℝ := η₀ / (16 * (n : ℝ))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let W : ℕ := ⌈2 * w₀ / (η₀ / 8)⌉₊
  have hW1 : 1 ≤ W := by
    have hxpos : (0 : ℝ) < 2 * w₀ / (η₀ / 8) := by positivity
    have hle : 2 * w₀ / (η₀ / 8) ≤ (W : ℝ) := Nat.le_ceil _
    have hWpos : 0 < W := by
      by_contra h
      have h0 : W = 0 := Nat.eq_zero_of_not_pos h
      rw [h0] at hle
      norm_num at hle
      linarith
    omega
  have hWw₀ : 2 * w₀ ≤ (W : ℝ) * (η₀ / 8) := by
    have hstep8 : 0 < η₀ / 8 := by positivity
    have hle : 2 * w₀ / (η₀ / 8) ≤ (W : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hle hstep8.le
    have hcancel : (2 * w₀ / (η₀ / 8)) * (η₀ / 8) = 2 * w₀ := by
      field_simp [hstep8.ne']
    rwa [hcancel] at hmul
  let gW : ℝ := g / (W : ℝ)
  have hgW : 0 < gW := by
    dsimp [gW]
    have hWpos : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
    positivity
  -- Constants from the chain iteration.
  obtain ⟨Ck, gk, hgk, hCk, hCk5, hchain⟩ :=
    exists_chain_bound κ 5 θ gW hκ (by norm_num) hθ hgW (n + 1) (by omega)
  refine ⟨gk, hgk, ?_⟩
  intro δ hδ
  -- Large enough `R` for all numerical inequalities.
  have hRgrow : ∀ᶠ R : ℝ in atTop,
      1 ≤ R ∧ 40 ≤ q * R ∧ 12 ≤ η₀ * R ∧ 5 ≤ c₂' * R := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (40 / q),
      eventually_ge_atTop (12 / η₀), eventually_ge_atTop (5 / c₂')]
      with R hR1 hdiv1 hdiv2 hdiv3
    have hqR : 40 ≤ q * R := by
      have h := (div_le_iff₀ hq).mp hdiv1
      linarith
    have hηR : 12 ≤ η₀ * R := by
      have h := (div_le_iff₀ hη₀).mp hdiv2
      linarith
    have hc2R : 5 ≤ c₂' * R := by
      have h := (div_le_iff₀ hc₂').mp hdiv3
      linarith
    exact ⟨hR1, hqR, hηR, hc2R⟩
  filter_upwards [hgood δ hδ, hchain, hRgrow] with R hgoodR hchainR hRgrow
  rcases hRgrow with ⟨hR1, hqR40, hηR12, hc2R5⟩
  have hRpos : 0 < R := by linarith
  have hRnonneg : 0 ≤ R := by linarith
  have hR2nonneg : 0 ≤ R ^ 2 := sq_nonneg R
  have hR4nonneg : 0 ≤ R ^ 4 := by positivity
  -- Good blocks with `c₂` imply good blocks with `c₂'`.
  let G₂ : Set IncrementTree := {J | IsGoodBlock q₀ c₁ c₂ c₃ η δ κ d w₀ R J}
  let G₂' : Set IncrementTree := {J | IsGoodBlock q₀ c₁ c₂' c₃ η δ κ d w₀ R J}
  have hG₂'weight : ENNReal.ofReal (g / R ^ 2) ≤
      ∑' J, G₂'.indicator IncrementTree.weight J := by
    have hmono : G₂ ⊆ G₂' := fun J hJ =>
      IsGoodBlock.mono_c₂ (J := J) hJ (min_le_left _ _) hRnonneg
    refine le_trans hgoodR ?_
    apply ENNReal.tsum_le_tsum
    intro J
    by_cases hJ : J ∈ G₂
    · rw [Set.indicator_of_mem hJ, Set.indicator_of_mem (hmono hJ)]
    · rw [Set.indicator_of_notMem hJ]
      exact bot_le
  -- Window of depths.
  let L : ℝ := (d - w₀) * R
  let step : ℝ := η₀ * R / 8
  let U : ℝ := (d + w₀) * R
  have hstep_pos : 0 < step := by dsimp [step]; positivity
  have hL_pos : 0 < L := by
    have hdw : 0 < d - w₀ := by linarith
    dsimp [L]; positivity
  have hU_pos : 0 < U := by
    have hdw : 0 < d + w₀ := by linarith
    dsimp [U]; positivity
  have hU_le : U ≤ L + (W : ℝ) * step := by
    have h1 : 2 * w₀ * R ≤ ((W : ℝ) * (η₀ / 8)) * R :=
      mul_le_mul_of_nonneg_right hWw₀ hRnonneg
    have hstep_eq : (W : ℝ) * step = ((W : ℝ) * (η₀ / 8)) * R := by
      dsimp [step]; ring
    have hU_eq : U = L + 2 * w₀ * R := by dsimp [L, U]; ring
    rw [hU_eq, hstep_eq]
    linarith
  let low : ℕ → ℝ := fun j => L + (j : ℝ) * step
  let high : ℕ → ℝ := fun j => min (L + ((j + 1 : ℕ) : ℝ) * step) U
  let Gset : ℕ → Set IncrementTree := fun j =>
    {J | IsGoodBlock q₀ c₁ c₂' c₃ η δ κ d w₀ R J ∧
      ∃ μ : ℕ, low j ≤ (μ : ℝ) ∧ (μ : ℝ) ≤ high j ∧
        IsDepth (cornerVertex J.plane) J.vertexLabel μ}
  have hcover : G₂' ⊆ ⋃ j ∈ Finset.range W, Gset j := by
    intro J hJ
    change IsGoodBlock q₀ c₁ c₂' c₃ η δ κ d w₀ R J at hJ
    rcases hJ.exists_isDepth with ⟨μ, hDepth, hμw, -⟩
    have hμL : L ≤ (μ : ℝ) := by
      have := (abs_le.mp hμw).1
      dsimp [L]
      linarith
    have hμU : (μ : ℝ) ≤ U := by
      have := (abs_le.mp hμw).2
      dsimp [U]
      linarith
    obtain ⟨j, hjW, hlowj, hhighj⟩ :=
      exists_window_of_mem hstep_pos hW1 hU_le hμL hμU
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjW, ?_⟩
    exact ⟨hJ, μ, hlowj, hhighj, hDepth⟩
  have hsum_ind :
      (∑' J, G₂'.indicator IncrementTree.weight J) ≤
        ∑ j ∈ Finset.range W, ∑' J, (Gset j).indicator IncrementTree.weight J := by
    calc
      (∑' J, G₂'.indicator IncrementTree.weight J) ≤
          ∑' J, ∑ j ∈ Finset.range W, (Gset j).indicator IncrementTree.weight J := by
        apply ENNReal.tsum_le_tsum
        intro J
        by_cases hJ : J ∈ G₂'
        · rw [Set.indicator_of_mem hJ]
          rcases Set.mem_iUnion₂.mp (hcover hJ) with ⟨j, hjrange, hJG⟩
          have hterm : (Gset j).indicator IncrementTree.weight J = IncrementTree.weight J :=
            Set.indicator_of_mem hJG IncrementTree.weight
          rw [← hterm]
          exact Finset.single_le_sum (f := fun k => (Gset k).indicator IncrementTree.weight J)
            (fun k _ => bot_le) hjrange
        · rw [Set.indicator_of_notMem hJ]
          exact bot_le
      _ = ∑ j ∈ Finset.range W, ∑' J, (Gset j).indicator IncrementTree.weight J :=
        ennreal_tsum_finset_sum _ _
  have hsum_lower : ENNReal.ofReal (g / R ^ 2) ≤
      ∑ j ∈ Finset.range W, ∑' J, (Gset j).indicator IncrementTree.weight J :=
    hG₂'weight.trans hsum_ind
  have hg_eq : ENNReal.ofReal (g / R ^ 2) =
      (W : ℝ≥0∞) * ENNReal.ofReal (gW / R ^ 2) := by
    dsimp [gW]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hWreal : ((W : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : W ≠ 0)
    have hR2ne : R ^ 2 ≠ 0 := by positivity
    field_simp [hWreal, hR2ne]
  have hne_range : (Finset.range W).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  have hopt : ∃ j ∈ Finset.range W,
      ENNReal.ofReal (gW / R ^ 2) ≤
        ∑' J, (Gset j).indicator IncrementTree.weight J := by
    refine ENNReal.exists_le_of_sum_le (s := Finset.range W) hne_range ?_
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hg_eq] using hsum_lower
  obtain ⟨j, hjrange, hjweight⟩ := hopt
  have hjW : j < W := Finset.mem_range.mp hjrange
  let S : Set IncrementTree := Gset j
  have hSweight : ENNReal.ofReal (gW / R ^ 2) ≤
      ∑' J, S.indicator IncrementTree.weight J := hjweight
  have hSprops : ∀ J ∈ S, J.IsPlanted ∧ κ * R ^ 4 ≤ J.numNodes ∧
      (J.numNodes : ℝ) ≤ 5 * R ^ 4 ∧
      ∀ i, ((J.contourHeights 0).getD i 0 : ℝ) ≤ 5 * R ^ 2 := by
    intro J hJ
    change IsGoodBlock q₀ c₁ c₂' c₃ η δ κ d w₀ R J ∧
      ∃ μ : ℕ, low j ≤ (μ : ℝ) ∧ (μ : ℝ) ≤ high j ∧
        IsDepth (cornerVertex J.plane) J.vertexLabel μ at hJ
    rcases hJ with ⟨hGB, -⟩
    refine ⟨hGB.isPlanted, hGB.le_numNodes, ?_, hGB.height_le⟩
    have h2 := hGB.numNodes_le
    nlinarith only [h2, hR4nonneg]
  have hAweight := hchainR S hSprops hSweight
  -- Depths and slice parameters.
  let D₁ : ℕ := ⌈low j⌉₊
  let D₂ : ℕ := ⌊high j⌋₊
  let E : ℕ := ⌈η₀ * R / 4⌉₊
  let H : ℕ := ⌊η₀ * R⌋₊
  let Q₀ : ℕ := ⌈q₀ * R⌉₊
  let Q : ℕ := ⌈q * R⌉₊
  let B : ℕ := ⌊3 * q * R⌋₊
  let P : ℕ := ⌈4 * q₀ * R⌉₊
  let A' : ℕ := ⌈η * R⌉₊
  let B' : ℕ := ⌊8 * q₀ * R⌋₊
  let C₁ : ℕ := ⌊c₁ * R⌋₊
  let C₂ : ℕ := ⌈c₂' * R⌉₊
  let δN : ℕ := ⌈δ * R⌉₊
  let m : ℕ := ⌈c₃ * R⌉₊
  let x : ℕ := n * ⌊θ * R⌋₊
  have hx_le : (x : ℝ) ≤ η₀ * R / 16 := by
    have hfl : (⌊θ * R⌋₊ : ℝ) ≤ θ * R :=
      Nat.floor_le (mul_nonneg hθ.le hRnonneg)
    have hxcast : (x : ℝ) = (n : ℝ) * (⌊θ * R⌋₊ : ℝ) := by
      dsimp [x]; push_cast; ring
    rw [hxcast]
    have := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg n)
    have hθeq : (n : ℝ) * θ = η₀ / 16 := by
      dsimp [θ]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
    calc
      (n : ℝ) * (⌊θ * R⌋₊ : ℝ) ≤ (n : ℝ) * (θ * R) := this
      _ = ((n : ℝ) * θ) * R := by ring
      _ = η₀ * R / 16 := by rw [hθeq]; ring
  have hlow_le_D₁ : low j ≤ (D₁ : ℝ) := Nat.le_ceil (low j)
  have hhigh_nonneg : 0 ≤ high j := by
    have h1 : 0 ≤ ((j + 1 : ℕ) : ℝ) * step := by positivity
    dsimp [high]
    exact (lt_min (by linarith [hL_pos, h1]) hU_pos).le
  have hD₂_le_high : (D₂ : ℝ) ≤ high j := by
    dsimp [D₂]
    exact Nat.floor_le hhigh_nonneg
  have hD₂_le : (D₂ : ℝ) ≤ (D₁ : ℝ) + η₀ * R / 8 := by
    have hhigh_le : high j ≤ low j + step := by
      dsimp [high]
      have hcast : L + ((j + 1 : ℕ) : ℝ) * step = low j + step := by
        dsimp [low]; push_cast; ring
      rw [hcast]
      exact min_le_left _ _
    have hstep_eq : step = η₀ * R / 8 := rfl
    have hlow_le : low j ≤ (D₁ : ℝ) := hlow_le_D₁
    linarith [hD₂_le_high, hhigh_le, hlow_le, hstep_eq]
  have hD₁_ge_L : (d - w₀) * R ≤ (D₁ : ℝ) := by
    have hlow_ge : L ≤ low j := by
      dsimp [low]
      have hnonneg : 0 ≤ (j : ℝ) * step := by positivity
      linarith [hL_pos, hnonneg]
    dsimp [L] at hlow_ge
    linarith [hlow_ge, hlow_le_D₁]
  have hD₂_le_U : (D₂ : ℝ) ≤ (d + w₀) * R := by
    have hhigh_le_U : high j ≤ U := by dsimp [high]; exact min_le_right _ _
    dsimp [U] at hhigh_le_U
    linarith [hD₂_le_high, hhigh_le_U]
  -- Numeric inequalities for the chain traversal theorem.
  have hE_ineq : D₂ + 2 * x ≤ D₁ + E := by
    have hreal : ((D₂ + 2 * x : ℕ) : ℝ) ≤ (D₁ : ℝ) + η₀ * R / 4 := by
      have h2x : (2 * x : ℝ) ≤ η₀ * R / 8 := by
        linarith [hx_le]
      push_cast
      linarith [hD₂_le, h2x]
    have := nat_le_of_le_add_ceil (a := D₂ + 2 * x) (b := D₁) (x := η₀ * R / 4) hreal
    simpa [E] using this
  have hB_le : (B : ℝ) ≤ 3 * q * R := by
    dsimp [B]
    exact Nat.floor_le (by positivity)
  have hhigh_ineq : 2 * x + (2 * B + 2) ≤ D₁ := by
    have hreal : ((2 * x + (2 * B + 2) : ℕ) : ℝ) ≤ (D₁ : ℝ) := by
      have h2x : (2 * x : ℝ) ≤ η₀ * R / 8 := by
        linarith [hx_le]
      have hηR_le : η₀ * R ≤ (1 / 5) * (q * R) := by
        have := mul_le_mul_of_nonneg_right hη₀_le_q5 hRnonneg
        nlinarith only [this]
      have h2x' : (2 * x : ℝ) ≤ (q * R) / 40 := by nlinarith only [h2x, hηR_le]
      have h2B : 2 * (B : ℝ) + 2 ≤ 6 * (q * R) + 2 := by nlinarith only [hB_le]
      have hLHS1 : (2 * x : ℝ) + (2 * (B : ℝ) + 2) ≤
          (q * R) / 40 + 6 * (q * R) + 2 := by linarith
      have hLHS2 : (q * R) / 40 + 6 * (q * R) + 2 ≤ (39 / 2) * (q * R) := by
        linarith [hqR40]
      have hdR : 20 * (q * R) ≤ d * R := by
        have := mul_le_mul_of_nonneg_right hd hRnonneg
        nlinarith only [this]
      have hwR : w₀ * R ≤ (1 / 2) * (q * R) := by
        have := mul_le_mul_of_nonneg_right hw₀_le_q hRnonneg
        nlinarith only [this]
      have hRHS : (39 / 2) * (q * R) ≤ (d - w₀) * R := by
        nlinarith only [hdR, hwR]
      have hLHS : (2 * x : ℝ) + (2 * (B : ℝ) + 2) ≤ (d - w₀) * R := by
        linarith
      push_cast
      linarith [hLHS, hD₁_ge_L]
    exact_mod_cast hreal
  have hE_lt_ηR : (E : ℝ) < η₀ * R := by
    have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ η₀ * R / 4 by positivity)
    dsimp [E]
    nlinarith only [hceil, hηR12]
  have hEH : E ≤ H := by
    dsimp [H]
    exact Nat.le_floor (le_of_lt hE_lt_ηR)
  have hH_le : (H : ℝ) ≤ η₀ * R := by
    dsimp [H]
    exact Nat.floor_le (by positivity)
  have hHQ : H < Q := by
    have hH1_le : H + 1 ≤ Q := by
      have hηR_le : η₀ * R ≤ (q / 5) * R :=
        mul_le_mul_of_nonneg_right hη₀_le_q5 hRnonneg
      have hreal : ((H + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by
        have hQ_ge : q * R ≤ (Q : ℝ) := by dsimp [Q]; exact Nat.le_ceil _
        push_cast
        nlinarith only [hH_le, hηR_le, hqR40, hQ_ge]
      exact_mod_cast hreal
    omega
  have hQ₀E : Q₀ + E ≤ Q := by
    have hQ₀_lt : (Q₀ : ℝ) < q₀ * R + 1 := by
      dsimp [Q₀]
      exact Nat.ceil_lt_add_one (by positivity)
    have hE_lt : (E : ℝ) < η₀ * R / 4 + 1 := by
      dsimp [E]
      exact Nat.ceil_lt_add_one (by positivity)
    have hηR_le : η₀ * R ≤ (q / 5) * R :=
      mul_le_mul_of_nonneg_right hη₀_le_q5 hRnonneg
    have hq₀R : q₀ * R = (9 / 10) * (q * R) := by dsimp [q₀]; ring
    have hQ_ge : q * R ≤ (Q : ℝ) := by dsimp [Q]; exact Nat.le_ceil _
    have hreal : ((Q₀ + E : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast
      nlinarith only [hQ₀_lt, hE_lt, hηR_le, hqR40, hq₀R, hQ_ge]
    exact_mod_cast hreal
  have hHC : H ≤ C₁ := by
    have hreal : (H : ℝ) ≤ c₁ * R := by
      have hc1R : η₀ * R ≤ (c₁ / 2) * R :=
        mul_le_mul_of_nonneg_right hη₀_le_c₁ hRnonneg
      have hc1R_nonneg : 0 ≤ c₁ * R := by positivity
      nlinarith only [hH_le, hc1R]
    dsimp [C₁]
    exact Nat.le_floor hreal
  have hC : 2 * H + 2 < C₂ := by
    have h2η : 2 * η₀ ≤ c₂' / 2 := by linarith [hη₀_le_c₂']
    have h2ηR : 2 * η₀ * R ≤ (c₂' / 2) * R :=
      mul_le_mul_of_nonneg_right h2η hRnonneg
    have hC₂_ge : c₂' * R ≤ (C₂ : ℝ) := by dsimp [C₂]; exact Nat.le_ceil _
    have hreal : ((2 * H + 2 : ℕ) : ℝ) < (C₂ : ℝ) := by
      push_cast
      nlinarith only [hH_le, h2ηR, hc2R5, hC₂_ge]
    exact_mod_cast hreal
  have hP : B + C₂ ≤ P := by
    have hC₂_lt : (C₂ : ℝ) < c₂' * R + 1 := by
      dsimp [C₂]
      exact Nat.ceil_lt_add_one (by positivity)
    have hc2R_le : c₂' * R ≤ (q / 2) * R :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hRnonneg
    have hP_ge : 4 * q₀ * R ≤ (P : ℝ) := by dsimp [P]; exact Nat.le_ceil _
    have hq₀R : 4 * q₀ * R = (18 / 5) * (q * R) := by dsimp [q₀]; ring
    have hreal : ((B + C₂ : ℕ) : ℝ) ≤ (P : ℝ) := by
      push_cast
      nlinarith only [hB_le, hC₂_lt, hc2R_le, hqR40, hP_ge, hq₀R]
    exact_mod_cast hreal
  have hηR_half : η * R = η₀ * R / 2 := by dsimp [η]; ring
  have hA' : A' ≤ H - E := by
    have hA'_lt : (A' : ℝ) < η * R + 1 := by
      dsimp [A']
      exact Nat.ceil_lt_add_one (by positivity)
    have hE_lt : (E : ℝ) < η₀ * R / 4 + 1 := by
      dsimp [E]
      exact Nat.ceil_lt_add_one (by positivity)
    have hH_ge : η₀ * R - 1 ≤ (H : ℝ) := by
      have h := Nat.lt_floor_add_one (η₀ * R)
      dsimp [H]
      linarith
    have hsum : A' + E ≤ H := by
      have hreal : ((A' + E : ℕ) : ℝ) ≤ (H : ℝ) := by
        push_cast
        nlinarith only [hA'_lt, hE_lt, hH_ge, hηR12, hηR_half]
      exact_mod_cast hreal
    omega
  have hB' : 2 * B + 1 ≤ B' := by
    have hB'_floor : 8 * q₀ * R = (36 / 5) * (q * R) := by dsimp [q₀]; ring
    have hreal : ((2 * B + 1 : ℕ) : ℝ) ≤ 8 * q₀ * R := by
      push_cast
      nlinarith only [hB_le, hqR40, hB'_floor]
    dsimp [B']
    exact Nat.le_floor hreal
  have hm : 2 * B + 2 < (n - 1) * m := by
    have hm_ge : c₃ * R ≤ (m : ℝ) := by dsimp [m]; exact Nat.le_ceil _
    have hn1_nonneg : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmulR : 8 * q * R ≤ ((n - 1 : ℕ) : ℝ) * (c₃ * R) := by
      have := mul_le_mul_of_nonneg_right hn_c₃ hRnonneg
      nlinarith only [this]
    have hmmul : ((n - 1 : ℕ) : ℝ) * (c₃ * R) ≤ ((n - 1 : ℕ) : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm_ge hn1_nonneg
    have hreal : ((2 * B + 2 : ℕ) : ℝ) < (((n - 1) * m : ℕ) : ℝ) := by
      push_cast
      nlinarith only [hB_le, hqR40, hmulR, hmmul]
    exact_mod_cast hreal
  -- A block of the window is a good gate for the traversal theorem.
  have hS_trav : ∀ J ∈ S, ∃ μ : ℕ, D₁ ≤ μ ∧ μ ≤ D₂ ∧
      IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
      IsLeftConfluent (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
        Q₀ P C₁ C₂ δN ∧
      IsRightConfluent (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
        Q₀ P C₁ C₂ δN ∧
      IsGate (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ A' B' m := by
    intro J hJ
    change IsGoodBlock q₀ c₁ c₂' c₃ η δ κ d w₀ R J ∧
      ∃ μ : ℕ, low j ≤ (μ : ℝ) ∧ (μ : ℝ) ≤ high j ∧
        IsDepth (cornerVertex J.plane) J.vertexLabel μ at hJ
    rcases hJ with ⟨hGB, μ, hμlow, hμhigh, hμDepth⟩
    rcases hGB.exists_isDepth with ⟨μ₀, hμ₀Depth, -, hμ₀L, hμ₀Rc, hμ₀G⟩
    have hμeq : μ = μ₀ := isDepth_unique hμDepth hμ₀Depth
    subst μ
    refine ⟨μ₀, ?_, ?_, hμ₀Depth, ?_, ?_, ?_⟩
    · exact Nat.ceil_le.mpr hμlow
    · exact Nat.le_floor hμhigh
    · simpa [Q₀, P, C₁, C₂, δN] using hμ₀L
    · simpa [Q₀, P, C₁, C₂, δN] using hμ₀Rc
    · simpa [A', B', m] using hμ₀G
  -- The target set.
  let Target : Set IncrementTree :=
    {J | ∃ μ : ℕ, IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
      |(μ : ℝ) - d * R| ≤ w * R ∧
      IsRightTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
        Q B δN ∧
      IsLeftTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
        Q B δN}
  let A : Set IncrementTree :=
    {T | T.IsPlanted ∧ κ * R ^ 4 ≤ T.numNodes ∧
      (T.numNodes : ℝ) ≤ Ck * R ^ 4 ∧
      (∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ Ck * R ^ 2) ∧
      IsBlockChain S (n + 1) (((n + 1) - 1) * ⌊θ * R⌋₊) T}
  have hAT : A ⊆ Target := by
    intro T hT
    have hTchain : IsBlockChain S (n + 1) x T := by
      simpa [x, A] using hT.2.2.2.2
    obtain ⟨μ, hμD1, hμD2, hμDepth, hμRight, hμLeft⟩ :=
      hTchain.exists_isTraversal hS_trav hE_ineq hhigh_ineq hEH hHQ hQ₀E hHC hC hP hA' hB' hm
    have hμlo : d * R - w * R ≤ (μ : ℝ) := by
      have h1 : (D₁ : ℝ) ≤ (μ : ℝ) + (x : ℝ) := by exact_mod_cast hμD1
      have hw₀R : w₀ * R ≤ (w / 2) * R :=
        mul_le_mul_of_nonneg_right hw₀_le_w hRnonneg
      have hηR_le : η₀ * R ≤ w * R :=
        mul_le_mul_of_nonneg_right hη₀_le_w hRnonneg
      have hwRpos : 0 < w * R := mul_pos hw hRpos
      nlinarith only [h1, hD₁_ge_L, hx_le, hw₀R, hηR_le, hwRpos]
    have hμhi : (μ : ℝ) ≤ d * R + w * R := by
      have h2 : (μ : ℝ) ≤ (D₂ : ℝ) + (x : ℝ) := by exact_mod_cast hμD2
      have hw₀R : w₀ * R ≤ (w / 2) * R :=
        mul_le_mul_of_nonneg_right hw₀_le_w hRnonneg
      have hηR_le : η₀ * R ≤ w * R :=
        mul_le_mul_of_nonneg_right hη₀_le_w hRnonneg
      have hwRpos : 0 < w * R := mul_pos hw hRpos
      nlinarith only [h2, hD₂_le_U, hx_le, hw₀R, hηR_le, hwRpos]
    have habs : |(μ : ℝ) - d * R| ≤ w * R := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨μ, hμDepth, habs, ?_, ?_⟩
    · simpa [Q, B, δN] using hμRight
    · simpa [Q, B, δN] using hμLeft
  have hTarget_weight : ENNReal.ofReal (gk / R ^ 2) ≤
      ∑' T, Target.indicator IncrementTree.weight T := by
    refine le_trans hAweight ?_
    apply ENNReal.tsum_le_tsum
    intro T
    by_cases hT : T ∈ A
    · rw [Set.indicator_of_mem hT, Set.indicator_of_mem (hAT hT)]
    · rw [Set.indicator_of_notMem hT]
      exact bot_le
  simpa [Target, Q, B, δN] using hTarget_weight

/-- **Slices with the traversal property.** The weight of the trees of depth `d * R`, up to `w * R`,
whose slice has the traversal property from both sides, with an error `δ * R`, is at least of the
order of `1 / R ^ 2`. The constant does not depend on `δ`. -/
theorem exists_le_tsum_isTraversal
    {q d w : ℝ} (hq : 0 < q) (hd : 20 * q ≤ d) (hw : 0 < w) :
    ∃ g : ℝ, 0 < g ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop,
      ENNReal.ofReal (g / R ^ 2) ≤
        ∑' J : IncrementTree,
          {J | ∃ μ : ℕ, IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
            |(μ : ℝ) - d * R| ≤ w * R ∧
            IsRightTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
              ⌈q * R⌉₊ ⌊3 * q * R⌋₊ ⌈δ * R⌉₊ ∧
            IsLeftTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
              ⌈q * R⌉₊ ⌊3 * q * R⌋₊ ⌈δ * R⌉₊}.indicator IncrementTree.weight J :=
  exists_le_tsum_isTraversal_aux exists_le_tsum_isGoodBlock hq hd hw

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FirstHit
public import BrownianMap.Quadrangulations.HitTransfer
public import BrownianMap.Quadrangulations.GoodScales
public import BrownianMap.Quadrangulations.ForestSize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Good scales in uniform trees

`NoGoodScale` is the event that the contour of a tree hits zero by a given time and that none of
finitely many scales is good for the line read from this first zero. `exists_tsum_noGoodScale_le`
bounds its probability for a uniform tree with a given number of edges: exponential decay in the
number of scales, and an error of order `(b / x) ^ 2`.
-/

@[expose] public section
open scoped ENNReal

namespace BrownianMap.IncrementTree

open SpineChain

/-- The contour of the tree with root label `x` hits `0` at a time at most `t`, and none of
the scales `R 0, ..., R (M - 1)` is good for the line read from this first zero to its first
vertex of label `b`. -/
def NoGoodScale (θ : BlockParam) (c : ℝ) (R : ℕ → ℝ) (G : ℕ → Set IncrementTree)
    (M b x : ℕ) (t : ℝ) (T : IncrementTree) : Prop :=
  ∃ (l : List SpineStep) (S : IncrementTree), assemble l S = T ∧ IsFirstHit l x ∧
    ((exploredLabels l x).length : ℝ) ≤ t ∧
    ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (upTo b (ascent l x S))

private lemma assemble_not_allPos' {l : List SpineStep} {R : IncrementTree} {x : ℤ}
    (h : IsFirstHit l x) : ¬ (assemble l R).AllPos x := by
  intro hpos
  let y : ℤ := x + (l.map fun a => (a.incr : ℤ)).sum
  have hy0 : y = 0 := h.add_sum_eq_zero
  have hmemR : y ∈ R.contourLabels y :=
    (mem_contourLabels_iff R y y).2 (self_mem_vertexLabels R y)
  have hmem : y ∈ (assemble l R).contourLabels x := by
    rw [contourLabels_assemble]
    simp [hmemR, y]
  have hmemV : y ∈ (assemble l R).vertexLabels x :=
    (mem_contourLabels_iff (assemble l R) x y).1 hmem
  have hzero : (0 : ℤ) ∈ (assemble l R).vertexLabels x := by
    simpa [hy0] using hmemV
  exact (lt_irrefl (0 : ℤ)) (hpos 0 hzero)

open scoped Classical in
private lemma tsum_noGoodScale_eq_pair (θ : BlockParam) (c : ℝ) (R : ℕ → ℝ)
    (G : ℕ → Set IncrementTree) (M b x : ℕ) (t : ℝ) (n : ℕ) :
    (∑' T : IncrementTree,
      if T.numNodes = n ∧
        NoGoodScale θ c R G M b x t T then T.weight else 0) =
    (∑' u : List SpineStep × IncrementTree,
      if IsFirstHit u.1 x ∧ (assemble u.1 u.2).numNodes = n ∧
        ((exploredLabels u.1 x).length : ℝ) ≤ t ∧
        ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (upTo b (ascent u.1 x u.2)) then
        (assemble u.1 u.2).weight else 0) := by
  let S : Set (List SpineStep × IncrementTree) := {u | IsFirstHit u.1 (x : ℤ)}
  let Tset : Set IncrementTree := {T | ¬ T.AllPos (x : ℤ)}
  have hL : (∑' T : IncrementTree,
      if T.numNodes = n ∧ NoGoodScale θ c R G M b x t T then T.weight else 0) =
      ∑' T : Tset,
        (if T.1.numNodes = n ∧ NoGoodScale θ c R G M b x t T.1 then T.1.weight else 0) := by
    rw [tsum_subtype Tset (fun T : IncrementTree =>
      if T.numNodes = n ∧ NoGoodScale θ c R G M b x t T then T.weight else 0)]
    apply tsum_congr
    intro T
    dsimp only [Tset, Set.indicator]
    by_cases hP : T.numNodes = n ∧ NoGoodScale θ c R G M b x t T
    · have hnotpos : ¬ T.AllPos (x : ℤ) := by
        rcases hP.2 with ⟨l, S, hT, hhit, _, _⟩
        rw [← hT]
        exact assemble_not_allPos' hhit
      simp [hnotpos, hP]
    · by_cases hpos : T.AllPos (x : ℤ) <;> simp [hpos, hP]
  have hR : (∑' u : List SpineStep × IncrementTree,
      if IsFirstHit u.1 x ∧ (assemble u.1 u.2).numNodes = n ∧
        ((exploredLabels u.1 x).length : ℝ) ≤ t ∧
        ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (upTo b (ascent u.1 x u.2)) then
        (assemble u.1 u.2).weight else 0) =
      ∑' u : S,
        (if IsFirstHit u.1.1 x ∧ (assemble u.1.1 u.1.2).numNodes = n ∧
          ((exploredLabels u.1.1 x).length : ℝ) ≤ t ∧
          ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (upTo b (ascent u.1.1 x u.1.2)) then
          (assemble u.1.1 u.1.2).weight else 0) := by
    rw [tsum_subtype S (fun u : List SpineStep × IncrementTree =>
      if IsFirstHit u.1 x ∧ (assemble u.1 u.2).numNodes = n ∧
        ((exploredLabels u.1 x).length : ℝ) ≤ t ∧
        ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (upTo b (ascent u.1 x u.2)) then
        (assemble u.1 u.2).weight else 0)]
    apply tsum_congr
    intro u
    dsimp only [S, Set.indicator]
    by_cases hu : IsFirstHit u.1 x
    · simp [hu]
    · simp [hu]
  rw [hL, hR]
  let e : S ≃ Tset := Set.BijOn.equiv (fun u : List SpineStep × IncrementTree => assemble u.1 u.2)
    (by simpa only [S, Tset] using bijOn_assemble x)
  rw [← e.tsum_eq (fun T : Tset =>
    if T.1.numNodes = n ∧ NoGoodScale θ c R G M b x t T.1 then T.1.weight else 0)]
  apply tsum_congr
  intro u
  have hueq : (e u).1 = assemble u.1.1 u.1.2 := rfl
  rw [hueq]
  have hu : IsFirstHit u.1.1 (x : ℤ) := u.2
  have hiff : (assemble u.1.1 u.1.2).numNodes = n ∧
      NoGoodScale θ c R G M b x t (assemble u.1.1 u.1.2) ↔
      IsFirstHit u.1.1 x ∧ (assemble u.1.1 u.1.2).numNodes = n ∧
        ((exploredLabels u.1.1 x).length : ℝ) ≤ t ∧
        ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (upTo b (ascent u.1.1 x u.1.2)) := by
    constructor
    · rintro ⟨hn, l, S, hT, hl, hlen, hgood⟩
      have hpairs : (l, S) = (u.1.1, u.1.2) :=
        (bijOn_assemble x).injOn hl hu (by simpa using hT)
      have hl' : l = u.1.1 := congrArg Prod.fst hpairs
      have hS' : S = u.1.2 := congrArg Prod.snd hpairs
      refine ⟨hu, hn, ?_, ?_⟩
      · simpa [hl'] using hlen
      · intro j hj
        have := hgood j hj
        simpa [hl', hS'] using this
    · rintro ⟨_, hn, hlen, hgood⟩
      exact ⟨hn, u.1.1, u.1.2, rfl, hu, hlen, hgood⟩
  by_cases hP : (assemble u.1.1 u.1.2).numNodes = n ∧
      NoGoodScale θ c R G M b x t (assemble u.1.1 u.1.2)
  · rw [ite_eq_left hP, ite_eq_left (hiff.mp hP)]
  · have hnot : ¬ (IsFirstHit u.1.1 x ∧ (assemble u.1.1 u.1.2).numNodes = n ∧
        ((exploredLabels u.1.1 x).length : ℝ) ≤ t ∧
        ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (upTo b (ascent u.1.1 x u.1.2))) :=
      fun h => hP (hiff.mpr h)
    rw [ite_eq_right hP, ite_eq_right hnot]

open scoped Classical in
/-- **Good scales in uniform trees.** Among the trees with `n` edges and root label `x`, the
proportion of those that hit `0` by the time `(1 - κ) 2 n` with no good scale among `M` is at most
`C (√n / x ^ 2 * exp (-ρ M) + (b / x) ^ 2)`, where the rate `ρ` depends neither on `κ` nor on the
ratio `L` of the scales. -/
theorem exists_tsum_noGoodScale_le (θ : BlockParam) {c g : ℝ} (hc : 0 < c) (hg : 0 < g) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ R₀ : ℝ, ∀ κ : ℝ,
      0 < κ → κ < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (n M b x : ℕ) (R : ℕ → ℝ) (G : ℕ → Set IncrementTree), 4 ≤ κ * n → 1 ≤ b →
        b ≤ x → R₀ ≤ R 0 → (∀ j, R (j + 1) = L * R j) →
        (∀ j < M, ⌈θ.D * R j⌉₊ ≤ b) →
        (∀ j < M, ∀ T ∈ G j, ¬ Shallow (c * R j) T) →
        (∀ j < M, ENNReal.ofReal (g / R j ^ 2) ≤
          ∑' T : IncrementTree, if T ∈ G j then T.weight else 0) →
          ∑' T : IncrementTree,
              (if T.numNodes = n ∧ NoGoodScale θ c R G M b x ((1 - κ) * (2 * n)) T then
                T.weight else 0) ≤
            ENNReal.ofReal (C * (√n / x ^ 2 * Real.exp (-(ρ * M)) + b ^ 2 / x ^ 2)) *
              ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0 := by
  obtain ⟨ρ, hρ, L₀, hL₀, hgood⟩ := θ.exists_tsum_forall_not_goodScale_le hc hg
  refine ⟨ρ, hρ, L₀, hL₀, fun L hL => ?_⟩
  obtain ⟨R₀, hR₀⟩ := hgood L hL
  obtain ⟨C₂, hC₂pos, hlong⟩ := exists_tsum_isFirstHit_lt_exploreTime_le
  refine ⟨R₀, fun κ hκ0 hκ1 => ?_⟩
  let C : ℝ := 64 / (3 * κ) + 32 * C₂ / (3 * κ ^ 2)
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro n M b x R G hκn hb hbx hR0 hRstep hceil hG hwG
  let N₁ : ℕ := ⌊(1 - κ) * (2 * (n : ℝ))⌋₊
  let N : ℕ := ⌊(1 - 3 * κ / 4) * (2 * (n : ℝ))⌋₊
  have hnR4 : (4 : ℝ) ≤ κ * (n : ℝ) := hκn
  have hnsmall : κ * (n : ℝ) < (n : ℝ) := by nlinarith
  have hn_ge : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (le_trans hb hbx)
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_trans hb hbx)
  -- Arithmetic facts about N₁ and N
  have hN₁nonneg : 0 ≤ (1 - κ) * (2 * (n : ℝ)) := by nlinarith
  have hNnonneg : 0 ≤ (1 - 3 * κ / 4) * (2 * (n : ℝ)) := by nlinarith
  have hN₁floor : (N₁ : ℝ) ≤ (1 - κ) * (2 * (n : ℝ)) := by
    dsimp [N₁]
    exact Nat.floor_le hN₁nonneg
  have hNfloor : (N : ℝ) ≤ (1 - 3 * κ / 4) * (2 * (n : ℝ)) := by
    dsimp [N]
    exact Nat.floor_le hNnonneg
  have hNle : N ≤ 2 * n := by
    dsimp [N]
    apply Nat.floor_le_of_le
    have : (1 - 3 * κ / 4) * (2 * (n : ℝ)) ≤ (2 * n : ℕ) := by
      push_cast
      nlinarith
    exact this
  have hN₁add2 : N₁ + 2 ≤ N := by
    dsimp [N, N₁]
    have hfloor₁ : (⌊(1 - κ) * (2 * (n : ℝ))⌋₊ : ℝ) ≤ (1 - κ) * (2 * (n : ℝ)) :=
      Nat.floor_le hN₁nonneg
    have hx2ge : (1 - κ) * (2 * (n : ℝ)) + 2 ≤ (1 - 3 * κ / 4) * (2 * (n : ℝ)) := by
      nlinarith
    have hcast : ((⌊(1 - κ) * (2 * (n : ℝ))⌋₊ + 2 : ℕ) : ℝ) ≤
        (1 - 3 * κ / 4) * (2 * (n : ℝ)) := by
      push_cast
      linarith
    exact Nat.le_floor hcast
  have hN₁ltN : N₁ < N := by omega
  have h2n1N_ge : 3 * κ * (n : ℝ) / 2 ≤ 2 * (n : ℝ) + 1 - (N : ℝ) := by
    linarith
  have hNsub_ge : κ * (n : ℝ) / 4 ≤ (N : ℝ) - (N₁ : ℝ) := by
    have hx2lt : (1 - 3 * κ / 4) * (2 * (n : ℝ)) < (N : ℝ) + 1 := by
      dsimp [N]
      exact Nat.lt_floor_add_one _
    have hκn4 : 1 ≤ κ * (n : ℝ) / 4 := by linarith
    nlinarith
  have hN₁sub_pos : (0 : ℝ) < (N : ℝ) - (N₁ : ℝ) := by
    have : 0 < κ * (n : ℝ) / 4 := by linarith
    linarith
  -- Step 1: change variables to first-hit pairs
  have hpair := tsum_noGoodScale_eq_pair θ c R G M b x ((1 - κ) * (2 * n)) n
  -- Define the predicates
  obtain ⟨Sset, hSset⟩ : ∃ S : Set (List (IncrementTree × ℕ)),
      S = {q | ∀ j < M, ¬ θ.GoodScale c (R j) (G j) q} := ⟨_, rfl⟩
  let E : List SpineStep × IncrementTree → Prop := fun u =>
    IsFirstHit u.1 x ∧ (assemble u.1 u.2).numNodes = n ∧
      ((exploredLabels u.1 x).length : ℝ) ≤ (1 - κ) * (2 * n) ∧
      ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (upTo b (ascent u.1 x u.2))
  let E1 : List SpineStep × IncrementTree → Prop := fun u =>
    IsFirstHit u.1 x ∧ (assemble u.1 u.2).numNodes = n ∧
      (exploredLabels u.1 x).length + exploreTime (upTo b (ascent u.1 x u.2)) ≤ N ∧
      upTo b (ascent u.1 x u.2) ∈ Sset
  let E2 : List SpineStep × IncrementTree → Prop := fun u =>
    IsFirstHit u.1 x ∧ (assemble u.1 u.2).numNodes = n ∧
      (exploredLabels u.1 x).length ≤ N₁ ∧
      N < (exploredLabels u.1 x).length + exploreTime (upTo b (ascent u.1 x u.2))
  have hE_eq : (∑' u : List SpineStep × IncrementTree,
      if IsFirstHit u.1 x ∧ (assemble u.1 u.2).numNodes = n ∧
        ((exploredLabels u.1 x).length : ℝ) ≤ (1 - κ) * (2 * n) ∧
        ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (upTo b (ascent u.1 x u.2)) then
        (assemble u.1 u.2).weight else 0) =
      ∑' u : List SpineStep × IncrementTree,
        if E u then (assemble u.1 u.2).weight else 0 := rfl
  rw [hpair, hE_eq]
  -- Split into short and long cases
  have hsplit : (∑' u : List SpineStep × IncrementTree,
        if E u then (assemble u.1 u.2).weight else 0) ≤
      (∑' u : List SpineStep × IncrementTree,
        if E1 u then (assemble u.1 u.2).weight else 0) +
      (∑' u : List SpineStep × IncrementTree,
        if E2 u then (assemble u.1 u.2).weight else 0) := by
    calc
      (∑' u : List SpineStep × IncrementTree,
          if E u then (assemble u.1 u.2).weight else 0) ≤
          ∑' u : List SpineStep × IncrementTree,
            ((if E1 u then (assemble u.1 u.2).weight else 0) +
              (if E2 u then (assemble u.1 u.2).weight else 0)) := by
        apply ENNReal.tsum_le_tsum
        intro u
        by_cases hE : E u
        · rw [ite_eq_left hE]
          have hlenN₁ : (exploredLabels u.1 x).length ≤ N₁ :=
            Nat.le_floor hE.2.2.1
          by_cases hle : (exploredLabels u.1 x).length +
              exploreTime (upTo b (ascent u.1 x u.2)) ≤ N
          · have hmem : upTo b (ascent u.1 x u.2) ∈ Sset := by
              rw [hSset]
              exact hE.2.2.2
            have hE1 : E1 u := ⟨hE.1, hE.2.1, hle, hmem⟩
            rw [ite_eq_left hE1]
            exact le_add_right le_rfl
          · have hgt : N < (exploredLabels u.1 x).length +
                exploreTime (upTo b (ascent u.1 x u.2)) := Nat.lt_of_not_ge hle
            have hnotE1 : ¬ E1 u := fun h => hle h.2.2.1
            have hE2 : E2 u := ⟨hE.1, hE.2.1, hlenN₁, hgt⟩
            rw [ite_eq_right hnotE1, ite_eq_left hE2]
            simp
        · rw [ite_eq_right hE]
          exact bot_le
      _ = _ := ENNReal.tsum_add
  -- Bound the short case
  have hE1_raw := tsum_isFirstHit_numNodes_eq_le n N x b hb hbx hNle Sset
  have hE1 : (∑' u : List SpineStep × IncrementTree,
        if E1 u then (assemble u.1 u.2).weight else 0) ≤
      ENNReal.ofReal (2 / (2 * (n : ℝ) + 1 - (N : ℝ)) *
          (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)))) *
        ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit b 0 q ∧ q ∈ Sset then decWeight 0 q else 0 := by
    have heq : (∑' u : List SpineStep × IncrementTree,
        if E1 u then (assemble u.1 u.2).weight else 0) =
        ∑' u : List SpineStep × IncrementTree,
          if IsFirstHit u.1 x ∧ (assemble u.1 u.2).numNodes = n ∧
            (exploredLabels u.1 x).length + exploreTime (upTo b (ascent u.1 x u.2)) ≤ N ∧
            upTo b (ascent u.1 x u.2) ∈ Sset then
            (assemble u.1 u.2).weight else 0 := by
      apply tsum_congr
      intro u
      apply ite_congr
      · exact propext (by simp [E1])
      · intro _; rfl
      · intro _; rfl
    rw [heq]
    exact hE1_raw
  have hSset_eq : (∑' q : List (IncrementTree × ℕ),
        if IsDecVisit b 0 q ∧ q ∈ Sset then decWeight 0 q else 0) =
      ∑' q : List (IncrementTree × ℕ),
        if IsDecVisit b 0 q ∧ ∀ j < M, ¬ θ.GoodScale c (R j) (G j) q then
          decWeight 0 q else 0 := by
    apply tsum_congr
    intro q
    have hmem : q ∈ Sset ↔ ∀ j < M, ¬ θ.GoodScale c (R j) (G j) q := by
      rw [hSset]
      rfl
    by_cases h1 : IsDecVisit b 0 q <;>
      by_cases h2 : ∀ j < M, ¬ θ.GoodScale c (R j) (G j) q <;>
      simp [hmem, h1, h2]
  have hgood_sum := hR₀ M R G b hR0 hRstep hceil hG hwG
  have hE1_bound0 : (∑' u : List SpineStep × IncrementTree,
        if E1 u then (assemble u.1 u.2).weight else 0) ≤
      ENNReal.ofReal (2 / (2 * (n : ℝ) + 1 - (N : ℝ)) *
          (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)))) *
        ENNReal.ofReal (Real.exp (-(ρ * (M : ℝ)))) := by
    calc
      (∑' u : List SpineStep × IncrementTree,
          if E1 u then (assemble u.1 u.2).weight else 0) ≤
          ENNReal.ofReal (2 / (2 * (n : ℝ) + 1 - (N : ℝ)) *
            (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)))) *
            (∑' q : List (IncrementTree × ℕ),
              if IsDecVisit b 0 q ∧ q ∈ Sset then decWeight 0 q else 0) := hE1
      _ = ENNReal.ofReal (2 / (2 * (n : ℝ) + 1 - (N : ℝ)) *
            (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)))) *
            (∑' q : List (IncrementTree × ℕ),
              if IsDecVisit b 0 q ∧ ∀ j < M, ¬ θ.GoodScale c (R j) (G j) q then
                decWeight 0 q else 0) := by rw [hSset_eq]
      _ ≤ ENNReal.ofReal (2 / (2 * (n : ℝ) + 1 - (N : ℝ)) *
            (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)))) *
            ENNReal.ofReal (Real.exp (-(ρ * (M : ℝ)))) := by
        gcongr
  have hE1_bound : (∑' u : List SpineStep × IncrementTree,
        if E1 u then (assemble u.1 u.2).weight else 0) ≤
      ENNReal.ofReal (8 / (3 * κ * (n : ℝ) * (x : ℝ) ^ 2) *
        Real.exp (-(ρ * (M : ℝ)))) := by
    have hA1_nonneg : 0 ≤ 2 / (2 * (n : ℝ) + 1 - (N : ℝ)) *
        (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2))) := by
      apply mul_nonneg
      · apply div_nonneg (by norm_num)
        linarith
      · apply div_nonneg (by norm_num)
        positivity
    have hA1_le : 2 / (2 * (n : ℝ) + 1 - (N : ℝ)) *
        (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2))) ≤
        8 / (3 * κ * (n : ℝ) * (x : ℝ) ^ 2) := by
      have hden1 : 0 < 2 * (n : ℝ) + 1 - (N : ℝ) := by linarith
      have hden2 : 0 < 3 * κ * (n : ℝ) / 2 := by positivity
      have h1 : 2 / (2 * (n : ℝ) + 1 - (N : ℝ)) ≤ 4 / (3 * κ * (n : ℝ)) := by
        have := div_le_div_of_nonneg_left (a := (2 : ℝ))
          (by norm_num) hden2 h2n1N_ge
        have heq : 2 / (3 * κ * (n : ℝ) / 2) = 4 / (3 * κ * (n : ℝ)) := by
          field_simp [hκ0.ne', hnRpos.ne']
          norm_num
        rwa [heq] at this
      have h2 : 2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)) ≤ 2 / (x : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_left (a := (2 : ℝ)) (by norm_num)
        · positivity
        · nlinarith [hx1]
      have h1_nonneg : 0 ≤ 4 / (3 * κ * (n : ℝ)) := by positivity
      have h2_nonneg : 0 ≤ 2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)) := by positivity
      calc
        2 / (2 * (n : ℝ) + 1 - (N : ℝ)) * (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)))
            ≤ (4 / (3 * κ * (n : ℝ))) * (2 / (x : ℝ) ^ 2) :=
              mul_le_mul h1 h2 (by positivity) h1_nonneg
        _ = 8 / (3 * κ * (n : ℝ) * (x : ℝ) ^ 2) := by
              field_simp [hκ0.ne', hnRpos.ne', hxpos.ne']
              ring
    calc
      (∑' u : List SpineStep × IncrementTree,
          if E1 u then (assemble u.1 u.2).weight else 0)
          ≤ ENNReal.ofReal (2 / (2 * (n : ℝ) + 1 - (N : ℝ)) *
              (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)))) *
              ENNReal.ofReal (Real.exp (-(ρ * (M : ℝ)))) := hE1_bound0
      _ = ENNReal.ofReal ((2 / (2 * (n : ℝ) + 1 - (N : ℝ)) *
              (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)))) *
              Real.exp (-(ρ * (M : ℝ)))) := by
            rw [← ENNReal.ofReal_mul hA1_nonneg]
      _ ≤ ENNReal.ofReal (8 / (3 * κ * (n : ℝ) * (x : ℝ) ^ 2) *
              Real.exp (-(ρ * (M : ℝ)))) := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_right hA1_le (Real.exp_pos _).le
  -- Bound the long case
  have hE2_raw := hlong n N₁ N x b hb hbx hN₁ltN hNle
  have hE2_bound0 : (∑' u : List SpineStep × IncrementTree,
        if E2 u then (assemble u.1 u.2).weight else 0) ≤
      ENNReal.ofReal (C₂ * (b : ℝ) ^ 2 /
        ((2 * (n : ℝ) + 1 - (N : ℝ)) * (x : ℝ) ^ 2 * √((N : ℝ) - (N₁ : ℝ)))) := hE2_raw
  have hE2_bound : (∑' u : List SpineStep × IncrementTree,
        if E2 u then (assemble u.1 u.2).weight else 0) ≤
      ENNReal.ofReal (4 * C₂ * (b : ℝ) ^ 2 /
        (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ))) := by
    have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * √(n : ℝ) := by
      calc
        (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_add hnRpos 1 (1 / 2)
        _ = (n : ℝ) * √(n : ℝ) := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hn32pos : (0 : ℝ) < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hnRpos _
    have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnRpos
    -- Compare the denominators
    have hsq_le : (κ / 2 * √(n : ℝ)) ^ 2 ≤ κ * (n : ℝ) / 4 := by
      rw [mul_pow, Real.sq_sqrt hnRpos.le]
      have hκeq : (κ / 2) ^ 2 = κ ^ 2 / 4 := by ring
      rw [hκeq]
      have : κ ^ 2 ≤ κ := by nlinarith
      nlinarith [hnRpos]
    have hsqrt_ge : κ / 2 * √(n : ℝ) ≤ √(κ * (n : ℝ) / 4) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact hsq_le
    have hden_ge : (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ)) / 4 ≤
        ((2 * (n : ℝ) + 1 - (N : ℝ)) * (x : ℝ) ^ 2 * √((N : ℝ) - (N₁ : ℝ))) := by
      have h1 : (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ)) / 4 =
          (3 * κ * (n : ℝ) / 2) * (x : ℝ) ^ 2 * (κ / 2 * √(n : ℝ)) := by
        rw [hn32]
        field_simp [hκ0.ne']
        ring
      rw [h1]
      have hA : 0 ≤ 3 * κ * (n : ℝ) / 2 := by positivity
      have hB : 0 ≤ (x : ℝ) ^ 2 := by positivity
      have hC : κ / 2 * √(n : ℝ) ≤ √((N : ℝ) - (N₁ : ℝ)) := by
        calc
          κ / 2 * √(n : ℝ) ≤ √(κ * (n : ℝ) / 4) := hsqrt_ge
          _ ≤ √((N : ℝ) - (N₁ : ℝ)) := Real.sqrt_le_sqrt hNsub_ge
      have h2 : (2 * (n : ℝ) + 1 - (N : ℝ)) ≥ 3 * κ * (n : ℝ) / 2 := h2n1N_ge
      have hstep1 : (3 * κ * (n : ℝ) / 2) * (x : ℝ) ^ 2 ≤
          (2 * (n : ℝ) + 1 - (N : ℝ)) * (x : ℝ) ^ 2 :=
        mul_le_mul h2 le_rfl hB (by linarith)
      have hB2 : 0 ≤ (2 * (n : ℝ) + 1 - (N : ℝ)) * (x : ℝ) ^ 2 :=
        mul_nonneg (by linarith) hB
      exact mul_le_mul hstep1 hC (by positivity) hB2
    have hnum_nonneg : 0 ≤ C₂ * (b : ℝ) ^ 2 := by positivity
    have hden_pos1 : 0 < (2 * (n : ℝ) + 1 - (N : ℝ)) * (x : ℝ) ^ 2 * √((N : ℝ) - (N₁ : ℝ)) := by
      have h1 : 0 < 2 * (n : ℝ) + 1 - (N : ℝ) := by linarith
      have h2 : 0 < (x : ℝ) ^ 2 := by positivity
      have h3 : 0 < √((N : ℝ) - (N₁ : ℝ)) := Real.sqrt_pos.2 hN₁sub_pos
      positivity
    have hden_pos2 : 0 < (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ)) / 4 := by
      positivity
    have hfraction : C₂ * (b : ℝ) ^ 2 /
          ((2 * (n : ℝ) + 1 - (N : ℝ)) * (x : ℝ) ^ 2 * √((N : ℝ) - (N₁ : ℝ))) ≤
        4 * C₂ * (b : ℝ) ^ 2 /
          (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
      have hstep := div_le_div_of_nonneg_left (a := C₂ * (b : ℝ) ^ 2)
        hnum_nonneg hden_pos2 hden_ge
      have heq : (C₂ * (b : ℝ) ^ 2) /
          ((3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ)) / 4) =
          4 * C₂ * (b : ℝ) ^ 2 /
            (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
        have hD : 3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
        field_simp [hD]
      rwa [heq] at hstep
    calc
      (∑' u : List SpineStep × IncrementTree,
          if E2 u then (assemble u.1 u.2).weight else 0)
          ≤ ENNReal.ofReal (C₂ * (b : ℝ) ^ 2 /
              ((2 * (n : ℝ) + 1 - (N : ℝ)) * (x : ℝ) ^ 2 * √((N : ℝ) - (N₁ : ℝ)))) := hE2_bound0
      _ ≤ ENNReal.ofReal (4 * C₂ * (b : ℝ) ^ 2 /
            (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ))) :=
        ENNReal.ofReal_le_ofReal hfraction
  -- Combine and divide by the mass of trees with n edges
  have hcombine : (∑' u : List SpineStep × IncrementTree,
        if E u then (assemble u.1 u.2).weight else 0) ≤
      ENNReal.ofReal (8 / (3 * κ * (n : ℝ) * (x : ℝ) ^ 2) *
          Real.exp (-(ρ * (M : ℝ))) +
        4 * C₂ * (b : ℝ) ^ 2 /
          (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ))) := by
    have hB1_nonneg : 0 ≤ 8 / (3 * κ * (n : ℝ) * (x : ℝ) ^ 2) *
        Real.exp (-(ρ * (M : ℝ))) := by positivity
    have hB2_nonneg : 0 ≤ 4 * C₂ * (b : ℝ) ^ 2 /
        (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ)) := by positivity
    calc
      (∑' u : List SpineStep × IncrementTree,
          if E u then (assemble u.1 u.2).weight else 0)
          ≤ _ + _ := hsplit
      _ ≤ ENNReal.ofReal (8 / (3 * κ * (n : ℝ) * (x : ℝ) ^ 2) *
            Real.exp (-(ρ * (M : ℝ)))) +
          ENNReal.ofReal (4 * C₂ * (b : ℝ) ^ 2 /
            (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ))) :=
        add_le_add hE1_bound hE2_bound
      _ = ENNReal.ofReal (8 / (3 * κ * (n : ℝ) * (x : ℝ) ^ 2) *
            Real.exp (-(ρ * (M : ℝ))) +
          4 * C₂ * (b : ℝ) ^ 2 /
            (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ))) := by
        rw [ENNReal.ofReal_add hB1_nonneg hB2_nonneg]
  -- Real inequality with the constant C
  have hreal_bound : 8 / (3 * κ * (n : ℝ) * (x : ℝ) ^ 2) *
        Real.exp (-(ρ * (M : ℝ))) +
        4 * C₂ * (b : ℝ) ^ 2 /
          (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ)) ≤
      C * (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ))) + (b : ℝ) ^ 2 / (x : ℝ) ^ 2) *
        (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) := by
    have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * √(n : ℝ) := by
      calc
        (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_add hnRpos 1 (1 / 2)
        _ = (n : ℝ) * √(n : ℝ) := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hn32pos : (0 : ℝ) < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hnRpos _
    have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnRpos
    have hB1_eq : 8 / (3 * κ * (n : ℝ) * (x : ℝ) ^ 2) *
        Real.exp (-(ρ * (M : ℝ))) =
        (64 / (3 * κ)) * (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ)))) *
          (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) := by
      rw [hn32]
      field_simp [hκ0.ne', hnRpos.ne', hxpos.ne', hsqrtn_pos.ne']
      ring
    have hB2_eq : 4 * C₂ * (b : ℝ) ^ 2 /
        (3 * κ ^ 2 * (x : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ)) =
        (32 * C₂ / (3 * κ ^ 2)) * ((b : ℝ) ^ 2 / (x : ℝ) ^ 2) *
          (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) := by
      have hD : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
      field_simp [hκ0.ne', hxpos.ne', hD]
      ring
    have hC1_nonneg : 0 ≤ 64 / (3 * κ) := by positivity
    have hC2_nonneg : 0 ≤ 32 * C₂ / (3 * κ ^ 2) := by positivity
    have ha_nonneg : 0 ≤ √(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ))) := by positivity
    have hbb_nonneg : 0 ≤ (b : ℝ) ^ 2 / (x : ℝ) ^ 2 := by positivity
    have hfac : 0 ≤ 1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ)) := by positivity
    have hsum_coeff : (64 / (3 * κ)) * (√(n : ℝ) / (x : ℝ) ^ 2 *
          Real.exp (-(ρ * (M : ℝ)))) +
        (32 * C₂ / (3 * κ ^ 2)) * ((b : ℝ) ^ 2 / (x : ℝ) ^ 2) ≤
        C * (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ))) +
          (b : ℝ) ^ 2 / (x : ℝ) ^ 2) := by
      have hC1b : 0 ≤ (64 / (3 * κ)) * ((b : ℝ) ^ 2 / (x : ℝ) ^ 2) :=
        mul_nonneg hC1_nonneg hbb_nonneg
      have hC2a : 0 ≤ (32 * C₂ / (3 * κ ^ 2)) *
          (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ)))) :=
        mul_nonneg hC2_nonneg ha_nonneg
      calc
        (64 / (3 * κ)) * (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ)))) +
            (32 * C₂ / (3 * κ ^ 2)) * ((b : ℝ) ^ 2 / (x : ℝ) ^ 2)
            ≤ ((64 / (3 * κ)) * (√(n : ℝ) / (x : ℝ) ^ 2 *
                Real.exp (-(ρ * (M : ℝ)))) +
                (32 * C₂ / (3 * κ ^ 2)) * ((b : ℝ) ^ 2 / (x : ℝ) ^ 2)) +
                ((64 / (3 * κ)) * ((b : ℝ) ^ 2 / (x : ℝ) ^ 2) +
                  (32 * C₂ / (3 * κ ^ 2)) * (√(n : ℝ) / (x : ℝ) ^ 2 *
                    Real.exp (-(ρ * (M : ℝ))))) := le_add_of_nonneg_right (add_nonneg hC1b hC2a)
        _ = C * (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ))) +
              (b : ℝ) ^ 2 / (x : ℝ) ^ 2) := by
            dsimp [C]
            ring
    rw [hB1_eq, hB2_eq]
    calc
      (64 / (3 * κ)) * (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ)))) *
          (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) +
          (32 * C₂ / (3 * κ ^ 2)) * ((b : ℝ) ^ 2 / (x : ℝ) ^ 2) *
            (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ)))
          = ((64 / (3 * κ)) * (√(n : ℝ) / (x : ℝ) ^ 2 *
              Real.exp (-(ρ * (M : ℝ)))) +
              (32 * C₂ / (3 * κ ^ 2)) * ((b : ℝ) ^ 2 / (x : ℝ) ^ 2)) *
              (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) := by ring
      _ ≤ C * (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ))) +
            (b : ℝ) ^ 2 / (x : ℝ) ^ 2) * (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hsum_coeff hfac
  -- Mass lower bound and final conclusion
  have hmass := le_tsum_numNodes_eq n hn_ge
  have hfinal_bound : (∑' u : List SpineStep × IncrementTree,
        if E u then (assemble u.1 u.2).weight else 0) ≤
      ENNReal.ofReal (C * (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ))) +
          (b : ℝ) ^ 2 / (x : ℝ) ^ 2) * (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ)))) :=
    hcombine.trans (ENNReal.ofReal_le_ofReal hreal_bound)
  calc
    (∑' u : List SpineStep × IncrementTree,
        if E u then (assemble u.1 u.2).weight else 0)
        ≤ ENNReal.ofReal (C * (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ))) +
          (b : ℝ) ^ 2 / (x : ℝ) ^ 2) * (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ)))) := hfinal_bound
    _ = ENNReal.ofReal (C * (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ))) +
          (b : ℝ) ^ 2 / (x : ℝ) ^ 2)) *
          ENNReal.ofReal (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) := by
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C * (√(n : ℝ) / (x : ℝ) ^ 2 * Real.exp (-(ρ * (M : ℝ))) +
          (b : ℝ) ^ 2 / (x : ℝ) ^ 2)) *
          (∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)

end BrownianMap.IncrementTree

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Barrier
public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.FirstHitLaw
public import BrownianMap.Quadrangulations.GoodScales
public import BrownianMap.Quadrangulations.ScaleShape
public import BrownianMap.Quadrangulations.TraversalTransfer
public import BrownianMap.Snake.Mirror

/-!
# Barriers on both sides from good scales

A good scale along the ancestral line of the first visit of the label `-r` gives a right barrier
when the trees of the scale have the traversal property from the right, and a left barrier when
the mirror images of the trees have the traversal property from the left.
-/

@[expose] public section

namespace BrownianMap

open IncrementTree SpineChain

private theorem node_getD_reverse {α : Type*} {l : List α} {N p : ℕ}
    (h : l.length = N + 1) (hp : p ≤ N) (d : α) :
    l.reverse.getD p d = l.getD (N - p) d := by
  have hlen : p < l.reverse.length := by rw [List.length_reverse, h]; omega
  have hq : N - p < l.length := by omega
  rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hq]
  rw [List.getElem_reverse]
  congr 1
  omega

private theorem contourHeights_mirror_getD (T : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    (T.mirror.contourHeights 0).getD p 0 =
      (T.contourHeights 0).getD (2 * T.numNodes - p) 0 := by
  rw [IncrementTree.contourHeights_mirror T 0]
  exact node_getD_reverse (length_contourHeights T 0) hp 0

private theorem contourLabels_mirror_getD (T : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    (T.mirror.contourLabels 0).getD p 0 =
      (T.contourLabels 0).getD (2 * T.numNodes - p) 0 := by
  rw [IncrementTree.contourLabels_mirror T 0]
  exact node_getD_reverse (length_contourLabels T 0) hp 0

private theorem cornerVertex_mirror_eq_iff (T : IncrementTree) {p q : ℕ}
    (hp : p ≤ 2 * T.numNodes) (hq : q ≤ 2 * T.numNodes) :
    cornerVertex T.mirror.plane p = cornerVertex T.mirror.plane q ↔
      cornerVertex T.plane (2 * T.numNodes - p) =
        cornerVertex T.plane (2 * T.numNodes - q) := by
  have hq' : q ≤ 2 * T.mirror.numNodes := by rwa [IncrementTree.numNodes_mirror]
  have hp' : p ≤ 2 * T.mirror.numNodes := by rwa [IncrementTree.numNodes_mirror]
  rcases le_total p q with hpq | hqp
  · rw [IncrementTree.cornerVertex_eq_iff T.mirror hpq hq',
      eq_comm (a := cornerVertex T.plane (2 * T.numNodes - p))
        (b := cornerVertex T.plane (2 * T.numNodes - q)),
      IncrementTree.cornerVertex_eq_iff T (by omega)
        (by omega : 2 * T.numNodes - p ≤ 2 * T.numNodes)]
    constructor
    · rintro ⟨hH, hmin⟩
      have hH' : (T.contourHeights 0).getD (2 * T.numNodes - q) 0 =
          (T.contourHeights 0).getD (2 * T.numNodes - p) 0 := by
        rw [← contourHeights_mirror_getD T hq, ← contourHeights_mirror_getD T hp]
        exact hH.symm
      refine ⟨hH', ?_⟩
      intro k hk1 hk2
      have hk : k ≤ 2 * T.numNodes := by omega
      let k' := 2 * T.numNodes - k
      have hk'1 : p ≤ k' := by omega
      have hk'2 : k' ≤ q := by omega
      have hk'le : k' ≤ 2 * T.numNodes := by omega
      have h := hmin k' hk'1 hk'2
      rw [contourHeights_mirror_getD T hp, contourHeights_mirror_getD T hk'le] at h
      have hksub : 2 * T.numNodes - k' = k := by omega
      rw [hksub] at h
      omega
    · rintro ⟨hH, hmin⟩
      have hH' : (T.mirror.contourHeights 0).getD p 0 =
          (T.mirror.contourHeights 0).getD q 0 := by
        rw [contourHeights_mirror_getD T hp, contourHeights_mirror_getD T hq]
        exact hH.symm
      refine ⟨hH', ?_⟩
      intro k hk1 hk2
      have hk : k ≤ 2 * T.numNodes := by omega
      rw [contourHeights_mirror_getD T hp, contourHeights_mirror_getD T hk]
      have h := hmin (2 * T.numNodes - k) (by omega) (by omega)
      omega
  · rw [eq_comm (a := cornerVertex T.mirror.plane p) (b := cornerVertex T.mirror.plane q),
      IncrementTree.cornerVertex_eq_iff T.mirror hqp hp',
      IncrementTree.cornerVertex_eq_iff T (by omega)
        (by omega : 2 * T.numNodes - q ≤ 2 * T.numNodes)]
    constructor
    · rintro ⟨hH, hmin⟩
      have hH' : (T.contourHeights 0).getD (2 * T.numNodes - p) 0 =
          (T.contourHeights 0).getD (2 * T.numNodes - q) 0 := by
        rw [← contourHeights_mirror_getD T hp, ← contourHeights_mirror_getD T hq]
        exact hH.symm
      refine ⟨hH', ?_⟩
      intro k hk1 hk2
      have hk : k ≤ 2 * T.numNodes := by omega
      let k' := 2 * T.numNodes - k
      have hk'1 : q ≤ k' := by omega
      have hk'2 : k' ≤ p := by omega
      have hk'le : k' ≤ 2 * T.numNodes := by omega
      have h := hmin k' hk'1 hk'2
      rw [contourHeights_mirror_getD T hq, contourHeights_mirror_getD T hk'le] at h
      have hksub : 2 * T.numNodes - k' = k := by omega
      rw [hksub] at h
      omega
    · rintro ⟨hH, hmin⟩
      have hH' : (T.mirror.contourHeights 0).getD q 0 =
          (T.mirror.contourHeights 0).getD p 0 := by
        rw [contourHeights_mirror_getD T hq, contourHeights_mirror_getD T hp]
        exact hH.symm
      refine ⟨hH', ?_⟩
      intro k hk1 hk2
      have hk : k ≤ 2 * T.numNodes := by omega
      rw [contourHeights_mirror_getD T hq, contourHeights_mirror_getD T hk]
      have h := hmin (2 * T.numNodes - k) (by omega) (by omega)
      omega

private theorem isLabelledContour_vertexLabel (T : IncrementTree) :
    IsLabelledContour (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel := by
  have h := isLabelledContour_cornerVertex T.plane (ℓ := T.vertexLabel)
    (fun u i h => by
      change |T.labelAt 0 (u ++ [i]) - T.labelAt 0 u| ≤ 1
      exact abs_labelAt_sub_le T 0 u i h)
  have hsize : T.plane.size = T.numNodes + 1 := size_plane T
  have hidx : 2 * (T.plane.size - 1) = 2 * T.numNodes := by omega
  rwa [hidx] at h

private theorem vertexLabel_cornerVertex_mirror (T : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    T.mirror.vertexLabel (cornerVertex T.mirror.plane p) =
      T.vertexLabel (cornerVertex T.plane (2 * T.numNodes - p)) := by
  rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex,
    contourLabels_mirror_getD T hp]

private theorem isDepth_mirror_iff (T : IncrementTree) {μ : ℕ} :
    IsDepth (cornerVertex T.plane) T.vertexLabel μ ↔
      IsDepth (cornerVertex T.mirror.plane) T.mirror.vertexLabel μ := by
  unfold IsDepth
  have h0 : T.mirror.vertexLabel (cornerVertex T.mirror.plane 0) =
      T.vertexLabel (cornerVertex T.plane 0) := by
    rw [vertexLabel_cornerVertex_mirror T (Nat.zero_le _), Nat.sub_zero]
    exact congrArg T.vertexLabel (isLabelledContour_vertexLabel T).last
  have hrange : Set.range T.mirror.vertexLabel = Set.range T.vertexLabel := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (isLabelledContour_vertexLabel T.mirror).exists_eq v
      have hp' : p ≤ 2 * T.numNodes := by
        have h := hp
        rwa [IncrementTree.numNodes_mirror] at h
      exact ⟨cornerVertex T.plane (2 * T.numNodes - p),
        (vertexLabel_cornerVertex_mirror T hp').symm⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨q, hq, rfl⟩ := (isLabelledContour_vertexLabel T).exists_eq v
      refine ⟨cornerVertex T.mirror.plane (2 * T.numNodes - q), ?_⟩
      have hq' : 2 * T.numNodes - q ≤ 2 * T.numNodes := Nat.sub_le _ _
      rw [vertexLabel_cornerVertex_mirror T hq']
      have hsub : 2 * T.numNodes - (2 * T.numNodes - q) = q := by omega
      rw [hsub]
  rw [hrange, h0]

private theorem isDepth_unique {V : Type*} {c : ℕ → V} {ℓ : V → ℤ} {μ ν : ℕ}
    (hμ : IsDepth c ℓ μ) (hν : IsDepth c ℓ ν) : μ = ν := by
  unfold IsDepth at hμ hν
  have h := le_antisymm (hμ.2 hν.1) (hν.2 hμ.1)
  omega

private theorem isSameContour_of_shift {J T : IncrementTree} {a M : ℕ}
    (hM : M = 2 * J.numNodes)
    (hbound : a + M ≤ 2 * T.numNodes)
    (hH : ∀ p ≤ M, (T.contourHeights 0).getD (a + p) 0 =
      (T.contourHeights 0).getD a 0 + (J.contourHeights 0).getD p 0)
    (hL : ∀ p ≤ M, (T.contourLabels 0).getD (a + p) 0 =
      (T.contourLabels 0).getD a 0 + (J.contourLabels 0).getD p 0) :
    IsSameContour (cornerVertex J.plane) J.vertexLabel
      (contourSegment (cornerVertex T.plane) a M) (T.vertexLabel ∘ Subtype.val) M
      ((T.contourLabels 0).getD a 0) := by
  refine ⟨?_, ?_⟩
  · intro p q hp hq
    have hseg_iff : contourSegment (cornerVertex T.plane) a M p =
        contourSegment (cornerVertex T.plane) a M q ↔
        cornerVertex T.plane (a + p) = cornerVertex T.plane (a + q) := by
      constructor
      · intro h
        have hv := congrArg Subtype.val h
        rw [coe_contourSegment _ _ hp, coe_contourSegment _ _ hq] at hv
        exact hv
      · intro h
        apply Subtype.ext
        rw [coe_contourSegment _ _ hp, coe_contourSegment _ _ hq]
        exact h
    rw [hseg_iff]
    rcases le_total p q with hpq | hpq
    · have hJiff := IncrementTree.cornerVertex_eq_iff J (by omega : p ≤ q)
        (by omega : q ≤ 2 * J.numNodes)
      have hTiff := IncrementTree.cornerVertex_eq_iff T (by omega : a + p ≤ a + q)
        (by omega : a + q ≤ 2 * T.numNodes)
      rw [hJiff, hTiff]
      constructor
      · rintro ⟨hHpq, hmin⟩
        refine ⟨by rw [hH p hp, hH q hq]; omega, ?_⟩
        intro k hk1 hk2
        let l := k - a
        have hkeq : a + l = k := by omega
        have hl1 : p ≤ l := by omega
        have hl2 : l ≤ q := by omega
        have hlM : l ≤ M := le_trans hl2 hq
        rw [← hkeq, hH p hp, hH l hlM]
        have h := hmin l hl1 hl2
        omega
      · rintro ⟨hHpq, hmin⟩
        refine ⟨by rw [hH p hp, hH q hq] at hHpq; omega, ?_⟩
        intro l hl1 hl2
        have hlM : l ≤ M := le_trans hl2 hq
        have h := hmin (a + l) (by omega) (by omega)
        rw [hH p hp, hH l hlM] at h
        omega
    · have hJiff := IncrementTree.cornerVertex_eq_iff J (by omega : q ≤ p)
        (by omega : p ≤ 2 * J.numNodes)
      have hTiff := IncrementTree.cornerVertex_eq_iff T (by omega : a + q ≤ a + p)
        (by omega : a + p ≤ 2 * T.numNodes)
      rw [eq_comm (a := cornerVertex J.plane p) (b := cornerVertex J.plane q), hJiff,
        eq_comm (a := cornerVertex T.plane (a + p)) (b := cornerVertex T.plane (a + q)), hTiff]
      constructor
      · rintro ⟨hHpq, hmin⟩
        refine ⟨by rw [hH q hq, hH p hp]; omega, ?_⟩
        intro k hk1 hk2
        let l := k - a
        have hkeq : a + l = k := by omega
        have hl1 : q ≤ l := by omega
        have hl2 : l ≤ p := by omega
        have hlM : l ≤ M := le_trans hl2 hp
        rw [← hkeq, hH q hq, hH l hlM]
        have h := hmin l hl1 hl2
        omega
      · rintro ⟨hHpq, hmin⟩
        refine ⟨by rw [hH q hq, hH p hp] at hHpq; omega, ?_⟩
        intro l hl1 hl2
        have hlM : l ≤ M := le_trans hl2 hp
        have h := hmin (a + l) (by omega) (by omega)
        rw [hH q hq, hH l hlM] at h
        omega
  · intro p hp
    rw [Function.comp_apply, coe_contourSegment _ _ hp,
      IncrementTree.vertexLabel_cornerVertex T (a + p),
      IncrementTree.vertexLabel_cornerVertex J p, hL p hp]
    omega

private theorem mem_uIcc_sub_iff {a b c N : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    N - c ∈ Set.uIcc (N - a) (N - b) ↔ c ∈ Set.uIcc a b := by
  rw [Set.mem_uIcc, Set.mem_uIcc]
  omega

private theorem mem_uIcc_sub_iff' {a b c N : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    N - c ∈ Set.uIcc a b ↔ c ∈ Set.uIcc (N - a) (N - b) := by
  rw [Set.mem_uIcc, Set.mem_uIcc]
  omega

private theorem isFarPosition_mirror_iff (T : IncrementTree) {x : ℤ} {t s : ℕ}
    (ht : t ≤ 2 * T.numNodes) (hs : s ≤ 2 * T.numNodes) :
    IsFarPosition (fun p => (T.mirror.contourHeights 0).getD p 0)
        (fun p => (T.mirror.contourLabels 0).getD p 0) x
        (2 * T.numNodes - t) (2 * T.numNodes - s) ↔
      IsFarPosition (fun p => (T.contourHeights 0).getD p 0)
        (fun p => (T.contourLabels 0).getD p 0) x t s := by
  constructor
  · rintro ⟨q', hq'_mem, hq'_min, hq'_label⟩
    dsimp only at hq'_min hq'_label
    have hq'_le : q' ≤ 2 * T.numNodes := by
      rw [Set.mem_uIcc] at hq'_mem
      omega
    refine ⟨2 * T.numNodes - q', ?_, ?_, ?_⟩
    · exact (mem_uIcc_sub_iff' ht hs hq'_le).mpr hq'_mem
    · intro p hp_mem
      dsimp only
      have hp_le : p ≤ 2 * T.numNodes := by
        rw [Set.mem_uIcc] at hp_mem
        omega
      have hp'_mem : 2 * T.numNodes - p ∈
          Set.uIcc q' (2 * T.numNodes - s) := by
        have h := mem_uIcc_sub_iff' (a := q') (b := 2 * T.numNodes - s) (c := p)
          (N := 2 * T.numNodes) hq'_le (Nat.sub_le _ _) hp_le
        rw [show 2 * T.numNodes - (2 * T.numNodes - s) = s from by omega] at h
        exact h.mpr hp_mem
      have h := hq'_min (2 * T.numNodes - p) hp'_mem
      have h1 : (T.mirror.contourHeights 0).getD q' 0 =
          (T.contourHeights 0).getD (2 * T.numNodes - q') 0 :=
        contourHeights_mirror_getD T hq'_le
      have h2 : (T.mirror.contourHeights 0).getD (2 * T.numNodes - p) 0 =
          (T.contourHeights 0).getD p 0 := by
        rw [contourHeights_mirror_getD T (Nat.sub_le _ _)]
        congr 1
        omega
      rw [h1, h2] at h
      exact h
    · rw [contourLabels_mirror_getD T hq'_le] at hq'_label
      exact hq'_label
  · rintro ⟨q, hq_mem, hq_min, hq_label⟩
    dsimp only at hq_min hq_label
    have hq_le : q ≤ 2 * T.numNodes := by
      rw [Set.mem_uIcc] at hq_mem
      omega
    refine ⟨2 * T.numNodes - q, ?_, ?_, ?_⟩
    · exact (mem_uIcc_sub_iff ht hs hq_le).mpr hq_mem
    · intro p' hp'_mem
      dsimp only
      have hp'_le : p' ≤ 2 * T.numNodes := by
        rw [Set.mem_uIcc] at hp'_mem
        omega
      have hp_mem : 2 * T.numNodes - p' ∈ Set.uIcc q s :=
        (mem_uIcc_sub_iff' hq_le hs hp'_le).mpr hp'_mem
      have h := hq_min (2 * T.numNodes - p') hp_mem
      have h1 : (T.mirror.contourHeights 0).getD (2 * T.numNodes - q) 0 =
          (T.contourHeights 0).getD q 0 := by
        rw [contourHeights_mirror_getD T (Nat.sub_le _ _)]
        congr 1
        omega
      have h2 : (T.mirror.contourHeights 0).getD p' 0 =
          (T.contourHeights 0).getD (2 * T.numNodes - p') 0 :=
        contourHeights_mirror_getD T hp'_le
      rw [h1, h2]
      exact h
    · dsimp only
      rw [contourLabels_mirror_getD T (Nat.sub_le _ _)]
      have hsub : 2 * T.numNodes - (2 * T.numNodes - q) = q := by omega
      rw [hsub]
      exact hq_label

/-- **A good scale gives a right barrier**, if the trees of the set `S` have the traversal property
from the right. -/
theorem exists_isRightBarrier {θ : BlockParam} {c q d w R : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hβ₂ : 11 / 10 * q ≤ d - w - θ.β₂) (hβ₁ : d + w - θ.β₁ ≤ 13 / 10 * q)
    (hv : θ.v ≤ q / 20) (hc : c ≤ q / 20) (hdw : 3 * q ≤ d - w) (hD : d + w ≤ θ.D)
    {S : Set IncrementTree} {δ : ℕ}
    (hS : ∀ J ∈ S, ∃ μ : ℕ, IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
      |(μ : ℝ) - d * R| ≤ w * R ∧
      IsRightTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
        ⌈q * R⌉₊ ⌊3 * q * R⌋₊ δ)
    {r ε b s₀ s m : ℕ} {T : IncrementTree} {l : List SpineStep} {A : IncrementTree}
    (hT : assemble l A = T) (hl : IsFirstHit l r)
    (hgood : θ.GoodScale c R S (upTo b (ascent l r A))) (hbR : θ.D * R ≤ b)
    (hεR : (ε : ℝ) + 4 ≤ c * R)
    (hs₀ : IsFirstPosition (fun p => (T.contourLabels 0).getD p 0) (-r + ε) s₀)
    (hs : IsFirstPosition (fun p => (T.contourLabels 0).getD p 0) (-r) s)
    (hrise : ∀ p, s₀ ≤ p → p ≤ s → (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) ≤ -r + θ.K * R)
    (hmb : (T.contourLabels 0).getD m 0 ≤ -(r : ℤ) - b) :
    ∃ B : BarrierData, IsRightBarrier (cornerVertex T.plane) T.vertexLabel (-r) ε δ s₀ s m B ∧
      ∀ t, IsFarPosition (fun p => (T.contourHeights 0).getD p 0)
          (fun p => (T.contourLabels 0).getD p 0) (-r + b) t s →
        ¬ (B.left < t ∧ t < B.right) := by
  subst hT
  have hS' : ∀ J ∈ S, ∃ μ : ℕ, IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
      |(μ : ℝ) - d * R| ≤ w * R := by
    intro J hJ
    obtain ⟨μ, hd, hw, _⟩ := hS J hJ
    exact ⟨μ, hd, hw⟩
  obtain ⟨J, hJmem, B, hshape, hlow, hhigh, hlen, hform, hfar⟩ :=
    exists_isRightBarrierShape hR hq hβ₂ hβ₁ hv hc hdw hD hS' hl hgood hbR hεR
      hs hrise hmb
  obtain ⟨μ, hdepthJ, _hwdepthJ, htraversalJ⟩ := hS J hJmem
  have hTlab : IsLabelledContour (cornerVertex (assemble l A).plane)
      (2 * (assemble l A).numNodes) (assemble l A).vertexLabel :=
    isLabelledContour_vertexLabel (assemble l A)
  have hJlab : IsLabelledContour (cornerVertex J.plane) B.length J.vertexLabel := by
    rw [hlen]
    exact isLabelledContour_vertexLabel J
  have hm_le_N : m ≤ 2 * (assemble l A).numNodes := by
    by_contra hnot
    have hgt : 2 * (assemble l A).numNodes < m := by omega
    have hzero : ((assemble l A).contourLabels 0).getD m 0 = 0 := by
      rw [List.getD_eq_default]
      rw [length_contourLabels]
      omega
    have hDpos : (0 : ℝ) < θ.D := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
    have hbposR : (0 : ℝ) < (b : ℝ) := by
      have := mul_pos hDpos hR
      linarith
    have hbpos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hbposR
    omega
  have hbound : B.start + B.length ≤ 2 * (assemble l A).numNodes := by
    have h1 : B.start + B.length < B.right := hshape.start_add_lt
    have h2 : B.right ≤ m := hshape.right_le
    omega
  have hHshift : ∀ p ≤ B.length,
      ((assemble l A).contourHeights 0).getD (B.start + p) 0 =
        ((assemble l A).contourHeights 0).getD B.start 0 +
          (J.contourHeights 0).getD p 0 := by
    intro p hp
    exact (hform p (by omega)).1
  have hLshift : ∀ p ≤ B.length,
      ((assemble l A).contourLabels 0).getD (B.start + p) 0 =
        ((assemble l A).contourLabels 0).getD B.start 0 +
          (J.contourLabels 0).getD p 0 := by
    intro p hp
    exact (hform p (by omega)).2
  have hsame : IsSameContour (cornerVertex J.plane) J.vertexLabel
      (contourSegment (cornerVertex (assemble l A).plane) B.start B.length)
      ((assemble l A).vertexLabel ∘ Subtype.val) B.length
      (((assemble l A).contourLabels 0).getD B.start 0) :=
    isSameContour_of_shift hlen hbound hHshift hLshift
  have hseglab : IsLabelledContour
      (contourSegment (cornerVertex (assemble l A).plane) B.start B.length)
      B.length ((assemble l A).vertexLabel ∘ Subtype.val) :=
    hTlab.isLabelledContour_contourSegment hbound hshape.start_eq
  have hdepth_seg : IsDepth
      (contourSegment (cornerVertex (assemble l A).plane) B.start B.length)
      ((assemble l A).vertexLabel ∘ Subtype.val) μ :=
    (IsSameContour.isDepth_iff hsame hJlab hseglab).2 hdepthJ
  have hBdepth : B.depth = μ := isDepth_unique hshape.isDepth hdepth_seg
  have htraversal : IsRightTraversal
      (contourSegment (cornerVertex (assemble l A).plane) B.start B.length)
      B.length ((assemble l A).vertexLabel ∘ Subtype.val) B.depth B.low B.high δ := by
    rw [hBdepth, hlow, hhigh]
    rw [← hlen] at htraversalJ
    exact (IsSameContour.isRightTraversal_iff hsame hJlab hseglab).2 htraversalJ
  refine ⟨B, ⟨hshape, htraversal⟩, hfar⟩

/-- **A good scale of the mirror image gives a left barrier**, if the mirror images of the trees
of the set `S` have the traversal property from the left. -/
theorem exists_isLeftBarrier {θ : BlockParam} {c q d w R : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hβ₂ : 11 / 10 * q ≤ d - w - θ.β₂) (hβ₁ : d + w - θ.β₁ ≤ 13 / 10 * q)
    (hv : θ.v ≤ q / 20) (hc : c ≤ q / 20) (hdw : 3 * q ≤ d - w) (hD : d + w ≤ θ.D)
    {S : Set IncrementTree} {δ : ℕ}
    (hS : ∀ J ∈ S, ∃ μ : ℕ, IsDepth (cornerVertex J.mirror.plane) J.mirror.vertexLabel μ ∧
      |(μ : ℝ) - d * R| ≤ w * R ∧
      IsLeftTraversal (cornerVertex J.mirror.plane) (2 * J.numNodes) J.mirror.vertexLabel μ
        ⌈q * R⌉₊ ⌊3 * q * R⌋₊ δ)
    {r ε b s₀ s m : ℕ} {T : IncrementTree} {l : List SpineStep} {A : IncrementTree}
    (hT : assemble l A = T.mirror) (hl : IsFirstHit l r)
    (hgood : θ.GoodScale c R S (upTo b (ascent l r A))) (hbR : θ.D * R ≤ b)
    (hεR : (ε : ℝ) + 4 ≤ c * R)
    (hs₀ : IsLastPosition (fun p => (T.contourLabels 0).getD p 0) (2 * T.numNodes)
      (-r + ε) s₀)
    (hs : IsLastPosition (fun p => (T.contourLabels 0).getD p 0) (2 * T.numNodes) (-r) s)
    (hrise : ∀ p, s ≤ p → p ≤ s₀ →
      (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) ≤ -r + θ.K * R)
    (hmb : (T.contourLabels 0).getD m 0 ≤ -(r : ℤ) - b) :
    ∃ B : BarrierData, IsLeftBarrier (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel
      (-r) ε δ s₀ s m B ∧
      ∀ t ≤ 2 * T.numNodes, IsFarPosition (fun p => (T.contourHeights 0).getD p 0)
        (fun p => (T.contourLabels 0).getD p 0) (-r + b) t s →
        ¬ (B.left < t ∧ t < B.right) := by
  classical
  let N : ℕ := 2 * T.numNodes
  have hN_mirror : 2 * T.mirror.numNodes = N := by
    dsimp only [N]
    rw [IncrementTree.numNodes_mirror]
  have hs₀_le : s₀ ≤ N := hs₀.1
  have hs_le : s ≤ N := hs.1
  have hm_le : m ≤ N := by
    by_contra hnot
    have hgt : N < m := by omega
    have hzero : (T.contourLabels 0).getD m 0 = 0 := by
      rw [List.getD_eq_default]
      rw [length_contourLabels]
      dsimp only [N] at hgt
      omega
    have hDpos : (0 : ℝ) < θ.D := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
    have hbposR : (0 : ℝ) < (b : ℝ) := by
      have := mul_pos hDpos hR
      linarith
    have hbpos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hbposR
    omega
  have hS' : ∀ J ∈ S, ∃ μ : ℕ, IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
      |(μ : ℝ) - d * R| ≤ w * R := by
    intro J hJ
    obtain ⟨μ, hdepth, hw, _⟩ := hS J hJ
    exact ⟨μ, (isDepth_mirror_iff J).mpr hdepth, hw⟩
  have hs₀_mirror : IsFirstPosition
      (fun p => (T.mirror.contourLabels 0).getD p 0) (-r + ε) (N - s₀) := by
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [contourLabels_mirror_getD T (Nat.sub_le N s₀)]
      have hsub : N - (N - s₀) = s₀ := by omega
      rw [hsub]
      exact hs₀.2.1
    · intro p hp
      dsimp only
      have hp_le : p ≤ N := by omega
      have hq : s₀ < N - p := by omega
      rw [contourLabels_mirror_getD T hp_le]
      exact hs₀.2.2 (N - p) hq (Nat.sub_le _ _)
  have hs_mirror : IsFirstPosition
      (fun p => (T.mirror.contourLabels 0).getD p 0) (-r) (N - s) := by
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [contourLabels_mirror_getD T (Nat.sub_le N s)]
      have hsub : N - (N - s) = s := by omega
      rw [hsub]
      exact hs.2.1
    · intro p hp
      dsimp only
      have hp_le : p ≤ N := by omega
      have hq : s < N - p := by omega
      rw [contourLabels_mirror_getD T hp_le]
      exact hs.2.2 (N - p) hq (Nat.sub_le _ _)
  have hrise_mirror : ∀ p, N - s₀ ≤ p → p ≤ N - s →
      ((((T.mirror.contourLabels 0).getD p 0 : ℤ) : ℝ) ≤ -r + θ.K * R) := by
    intro p hp1 hp2
    have hp_le : p ≤ N := by omega
    rw [contourLabels_mirror_getD T hp_le]
    exact hrise (N - p) (by omega) (by omega)
  have hmb_mirror : (T.mirror.contourLabels 0).getD (N - m) 0 ≤ -(r : ℤ) - b := by
    rw [contourLabels_mirror_getD T (Nat.sub_le N m)]
    have hsub : N - (N - m) = m := by omega
    rw [hsub]
    exact hmb
  have hs' : IsFirstPosition
      (fun p => ((assemble l A).contourLabels 0).getD p 0) (-r) (N - s) := by
    rw [hT]
    exact hs_mirror
  have hrise' : ∀ p, N - s₀ ≤ p → p ≤ N - s →
      (((((assemble l A).contourLabels 0).getD p 0 : ℤ) : ℝ) ≤ -r + θ.K * R) := by
    rw [hT]
    exact hrise_mirror
  have hmb' : ((assemble l A).contourLabels 0).getD (N - m) 0 ≤ -(r : ℤ) - b := by
    rw [hT]
    exact hmb_mirror
  obtain ⟨J, hJmem, B', hshape', hlow', hhigh', hlen', hform', hfar'⟩ :=
    exists_isRightBarrierShape hR hq hβ₂ hβ₁ hv hc hdw hD hS' hl hgood hbR hεR
      hs' hrise' hmb'
  rw [hT] at hshape' hform' hfar'
  obtain ⟨μ, hdepthJmirror, _hwdepthJ, hleftTraversalJ⟩ := hS J hJmem
  have hbound' : B'.start + B'.length ≤ N := by
    have h1 := hshape'.start_add_lt
    have h2 := hshape'.right_le
    omega
  have hstart_le_N : B'.start ≤ N := by omega
  have hleft_le_N : B'.left ≤ N := by
    have h1 := hshape'.left_lt
    omega
  have hright_le_N : B'.right ≤ N := by
    have h1 := hshape'.right_le
    omega
  -- The depth of `B'` is the depth of `J` and of `J.mirror`.
  have hTmirlab : IsLabelledContour (cornerVertex T.mirror.plane)
      (2 * T.mirror.numNodes) T.mirror.vertexLabel :=
    isLabelledContour_vertexLabel T.mirror
  have hJlab' : IsLabelledContour (cornerVertex J.plane) B'.length J.vertexLabel := by
    rw [hlen']
    exact isLabelledContour_vertexLabel J
  have hbound'_mirror : B'.start + B'.length ≤ 2 * T.mirror.numNodes := by
    rwa [hN_mirror]
  have hHshift' : ∀ p ≤ B'.length,
      (T.mirror.contourHeights 0).getD (B'.start + p) 0 =
        (T.mirror.contourHeights 0).getD B'.start 0 +
          (J.contourHeights 0).getD p 0 := by
    intro p hp
    exact (hform' p (by omega)).1
  have hLshift' : ∀ p ≤ B'.length,
      (T.mirror.contourLabels 0).getD (B'.start + p) 0 =
        (T.mirror.contourLabels 0).getD B'.start 0 +
          (J.contourLabels 0).getD p 0 := by
    intro p hp
    exact (hform' p (by omega)).2
  have hsame'_J : IsSameContour (cornerVertex J.plane) J.vertexLabel
      (contourSegment (cornerVertex T.mirror.plane) B'.start B'.length)
      (T.mirror.vertexLabel ∘ Subtype.val) B'.length
      ((T.mirror.contourLabels 0).getD B'.start 0) :=
    isSameContour_of_shift hlen' hbound'_mirror hHshift' hLshift'
  have hseglab'_J : IsLabelledContour
      (contourSegment (cornerVertex T.mirror.plane) B'.start B'.length)
      B'.length (T.mirror.vertexLabel ∘ Subtype.val) :=
    hTmirlab.isLabelledContour_contourSegment hbound'_mirror hshape'.start_eq
  have hdepthJ_from_seg : IsDepth (cornerVertex J.plane) J.vertexLabel B'.depth :=
    (IsSameContour.isDepth_iff hsame'_J hJlab' hseglab'_J).mp hshape'.isDepth
  have hdepthJmirror_from_seg : IsDepth (cornerVertex J.mirror.plane)
      J.mirror.vertexLabel B'.depth :=
    (isDepth_mirror_iff J).mp hdepthJ_from_seg
  have hBdepth_eq : B'.depth = μ :=
    isDepth_unique hdepthJmirror_from_seg hdepthJmirror
  -- The barrier data for `T`.
  let B : BarrierData :=
    { start := N - B'.start - B'.length
      length := B'.length
      depth := B'.depth
      drop := B'.drop
      low := B'.low
      high := B'.high
      rise := B'.rise
      left := N - B'.right
      right := N - B'.left }
  have hstart_eq : B.start = N - (B'.start + B'.length) := by
    dsimp only [B]
    omega
  have hstart_add : B.start + B.length = N - B'.start := by
    dsimp only [B]
    omega
  have hBb : B.start + B.length ≤ N := by
    rw [hstart_add]
    omega
  have hHstart : (T.contourHeights 0).getD B.start 0 =
      (T.mirror.contourHeights 0).getD B'.start 0 := by
    have hceq := (IncrementTree.cornerVertex_eq_iff T.mirror
      (Nat.le_add_right B'.start B'.length) (by rwa [hN_mirror])).mp hshape'.start_eq
    have h1 : (T.contourHeights 0).getD B.start 0 =
        (T.mirror.contourHeights 0).getD (B'.start + B'.length) 0 := by
      rw [hstart_eq, ← contourHeights_mirror_getD T hbound']
    rw [h1, ← hceq.1]
  have hLstart : (T.contourLabels 0).getD B.start 0 =
      (T.mirror.contourLabels 0).getD B'.start 0 := by
    have h1 : (T.contourLabels 0).getD B.start 0 =
        (T.mirror.contourLabels 0).getD (B'.start + B'.length) 0 := by
      rw [hstart_eq, ← contourLabels_mirror_getD T hbound']
    have h2 : (T.mirror.contourLabels 0).getD B'.start 0 =
        (T.mirror.contourLabels 0).getD (B'.start + B'.length) 0 := by
      rw [← IncrementTree.vertexLabel_cornerVertex T.mirror B'.start,
        ← IncrementTree.vertexLabel_cornerVertex T.mirror (B'.start + B'.length)]
      rw [hshape'.start_eq]
    rw [h1, ← h2]
  have hHblock : ∀ p ≤ B.length,
      (T.contourHeights 0).getD (B.start + p) 0 =
        (T.contourHeights 0).getD B.start 0 +
          (J.mirror.contourHeights 0).getD p 0 := by
    intro p hp
    dsimp only [B] at hp
    have hBb' : B.start + B'.length ≤ N := hBb
    have hpJ : p ≤ 2 * J.numNodes := by omega
    let q := B'.length - p
    have hq : q ≤ 2 * J.numNodes := by omega
    have hx : B.start + p ≤ N := by omega
    have harith' : B'.start + q = N - (B.start + p) := by
      dsimp only [q]
      omega
    have h1 : (T.contourHeights 0).getD (B.start + p) 0 =
        (T.mirror.contourHeights 0).getD (B'.start + q) 0 := by
      rw [harith', contourHeights_mirror_getD T (Nat.sub_le N (B.start + p))]
      congr 1
      omega
    rw [h1, (hform' q hq).1, hHstart]
    have hqeq : q = 2 * J.numNodes - p := by
      dsimp only [q]
      rw [hlen']
    rw [hqeq, ← contourHeights_mirror_getD J hpJ]
  have hLblock : ∀ p ≤ B.length,
      (T.contourLabels 0).getD (B.start + p) 0 =
        (T.contourLabels 0).getD B.start 0 +
          (J.mirror.contourLabels 0).getD p 0 := by
    intro p hp
    dsimp only [B] at hp
    have hBb' : B.start + B'.length ≤ N := hBb
    have hpJ : p ≤ 2 * J.numNodes := by omega
    let q := B'.length - p
    have hq : q ≤ 2 * J.numNodes := by omega
    have hx : B.start + p ≤ N := by omega
    have harith' : B'.start + q = N - (B.start + p) := by
      dsimp only [q]
      omega
    have h1 : (T.contourLabels 0).getD (B.start + p) 0 =
        (T.mirror.contourLabels 0).getD (B'.start + q) 0 := by
      rw [harith', contourLabels_mirror_getD T (Nat.sub_le N (B.start + p))]
      congr 1
      omega
    rw [h1, (hform' q hq).2, hLstart]
    have hqeq : q = 2 * J.numNodes - p := by
      dsimp only [q]
      rw [hlen']
    rw [hqeq, ← contourLabels_mirror_getD J hpJ]
  have hMblock : B.length = 2 * J.mirror.numNodes := by
    dsimp only [B]
    rw [hlen', IncrementTree.numNodes_mirror]
  have hsame_mirror : IsSameContour (cornerVertex J.mirror.plane) J.mirror.vertexLabel
      (contourSegment (cornerVertex T.plane) B.start B.length)
      (T.vertexLabel ∘ Subtype.val) B.length
      ((T.contourLabels 0).getD B.start 0) :=
    isSameContour_of_shift hMblock hBb hHblock hLblock
  have hTlab : IsLabelledContour (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel :=
    isLabelledContour_vertexLabel T
  have hstart_eqT : cornerVertex T.plane B.start =
      cornerVertex T.plane (B.start + B.length) := by
    have h := (cornerVertex_mirror_eq_iff T
      (p := B'.start + B'.length) (q := B'.start) hbound' hstart_le_N).mp
      hshape'.start_eq.symm
    rw [hstart_add, hstart_eq]
    exact h
  have hseglabT : IsLabelledContour
      (contourSegment (cornerVertex T.plane) B.start B.length)
      B.length (T.vertexLabel ∘ Subtype.val) :=
    hTlab.isLabelledContour_contourSegment hBb hstart_eqT
  have hJmirror_lab' : IsLabelledContour (cornerVertex J.mirror.plane)
      B.length J.mirror.vertexLabel := by
    rw [hMblock]
    exact isLabelledContour_vertexLabel J.mirror
  have hIsDepthB : IsDepth
      (contourSegment (cornerVertex T.plane) B.start B.length)
      (T.vertexLabel ∘ Subtype.val) B.depth := by
    dsimp only [B]
    rw [hBdepth_eq]
    exact (IsSameContour.isDepth_iff hsame_mirror hJmirror_lab' hseglabT).2 hdepthJmirror
  have hN_J : 2 * J.numNodes = B.length := by
    rw [hMblock, IncrementTree.numNodes_mirror]
  have hleftTraversalB : IsLeftTraversal
      (contourSegment (cornerVertex T.plane) B.start B.length)
      B.length (T.vertexLabel ∘ Subtype.val) B.depth B.low B.high δ := by
    rw [hN_J] at hleftTraversalJ
    have h := (IsSameContour.isLeftTraversal_iff hsame_mirror hJmirror_lab' hseglabT).2
      hleftTraversalJ
    dsimp only [B]
    rw [hBdepth_eq, hlow', hhigh']
    exact h
  have hshapeB : IsLeftBarrierShape (cornerVertex T.plane) N T.vertexLabel (-r) ε s₀ s m B := by
    refine
      { isAdmissible := by
          have h := hshape'.isAdmissible
          exact ⟨h.add_low_le, h.drop_add_le, h.high_le_depth, h.two_mul_drop_add_le⟩
        le_left := ?_
        left_lt := ?_
        start_add_le := ?_
        lt_right := ?_
        right_le := ?_
        left_eq_right := ?_
        label_left_le := ?_
        start_eq := hstart_eqT
        exists_visit := ?_
        isDepth := hIsDepthB
        label_start_eq := ?_
        lt_label := ?_
        le_label := ?_ }
    · have h1 := hshape'.right_le
      dsimp only [B]
      omega
    · have h1 := hshape'.start_add_lt
      dsimp only [B]
      omega
    · have h1 := hshape'.le_start
      dsimp only [B]
      omega
    · have h1 := hshape'.left_lt
      dsimp only [B]
      omega
    · dsimp only [B]
      omega
    · have h := (cornerVertex_mirror_eq_iff T hleft_le_N hright_le_N).mp
        hshape'.left_eq_right
      dsimp only [B]
      exact h.symm
    · dsimp only [B]
      rw [← vertexLabel_cornerVertex_mirror T hright_le_N]
      exact hshape'.label_right_le
    · obtain ⟨p', hp'_lt, hp'_ceq⟩ := hshape'.exists_visit
      have hp'_le : p' ≤ N := by omega
      have hpq : cornerVertex T.plane (N - p') = cornerVertex T.plane (N - B'.start) :=
        (cornerVertex_mirror_eq_iff T hp'_le hstart_le_N).mp hp'_ceq
      have hst : cornerVertex T.plane (N - (B'.start + B'.length)) =
          cornerVertex T.plane (N - B'.start) :=
        (cornerVertex_mirror_eq_iff T hbound' hstart_le_N).mp hshape'.start_eq.symm
      refine ⟨N - p', ?_, ?_, ?_⟩
      · omega
      · exact Nat.sub_le _ _
      · rw [hstart_eq]
        exact hpq.trans hst.symm
    · have hLv : T.vertexLabel (cornerVertex T.plane B.start) =
          T.mirror.vertexLabel (cornerVertex T.mirror.plane B'.start) := by
        rw [IncrementTree.vertexLabel_cornerVertex T B.start,
          IncrementTree.vertexLabel_cornerVertex T.mirror B'.start]
        exact hLstart
      dsimp only [B]
      rw [hLv]
      exact hshape'.label_start_eq
    · intro p hp1 hp2
      have hp_le : p ≤ N := le_trans hp2 hs_le
      let p' := N - p
      have hp'_le : p' ≤ N := Nat.sub_le _ _
      have hp'_ge : N - s ≤ p' := by omega
      have hp'_le_start : p' ≤ B'.start := by
        rw [hstart_add] at hp1
        omega
      have h := hshape'.lt_label p' hp'_ge hp'_le_start
      have hrev := vertexLabel_cornerVertex_mirror T hp'_le
      have hsub : N - p' = p := by omega
      rw [hrev, hsub] at h
      dsimp only [B]
      exact h
    · intro p hp1 hp2
      have hp_le : p ≤ N := by
        have hbeq : B.start = N - (B'.start + B'.length) := hstart_eq
        omega
      let p' := N - p
      have hp'_le : p' ≤ N := Nat.sub_le _ _
      have hp'_le_right : p' ≤ B'.right := by
        dsimp only [B] at hp1
        omega
      have hp'_ge : B'.start + B'.length ≤ p' := by
        have hbeq : B.start = N - (B'.start + B'.length) := hstart_eq
        omega
      have h := hshape'.le_label p' hp'_ge hp'_le_right
      have hrev := vertexLabel_cornerVertex_mirror T hp'_le
      have hsub : N - p' = p := by omega
      rw [hrev, hsub] at h
      dsimp only [B]
      exact h
  have hfarT : ∀ t ≤ N, IsFarPosition (fun p => (T.contourHeights 0).getD p 0)
      (fun p => (T.contourLabels 0).getD p 0) (-r + b) t s →
      ¬ (B.left < t ∧ t < B.right) := by
    intro t ht hfar_t hbetween
    have ht_mirror : IsFarPosition (fun p => (T.mirror.contourHeights 0).getD p 0)
        (fun p => (T.mirror.contourLabels 0).getD p 0) (-r + b) (N - t) (N - s) :=
      (isFarPosition_mirror_iff T ht hs_le).mpr hfar_t
    have hnot := hfar' (N - t) ht_mirror
    apply hnot
    dsimp only [B] at hbetween ⊢
    omega
  refine ⟨B, ⟨hshapeB, hleftTraversalB⟩, ?_⟩
  intro t ht hfar_t
  exact hfarT t ht hfar_t

end BrownianMap

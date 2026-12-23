/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CutGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Blocks of a labelled contour

This file defines blocks of a contour, embeds their cut graphs into the cut graph of
the whole contour, and proves that suitable walks cross a block.
-/

@[expose] public section

namespace BrownianMap

variable {V W X : Type*}

/-- The contour `c' 0, …, c' M` is the **block** of the contour `c 0, …, c N`
that starts at the position `a`, for the embedding `f` of its vertices: the positions
`a, …, a + M` visit the vertices of the block in the same order, and the vertices of
the block other than its root are not visited at other times. For the contour of a tree,
a vertex with the subtrees of a range of consecutive children is a block; in particular the
subtrees are blocks, and a single corner is a block with `M = 0`. -/
structure IsContourBlock (c : ℕ → V) (N : ℕ) (c' : ℕ → W) (M a : ℕ) (f : W → V) :
    Prop where
  /-- The block is a part of the contour. -/
  add_le : a + M ≤ N
  /-- The block is visited in the same order. -/
  apply_add (p : ℕ) : p ≤ M → c (a + p) = f (c' p)
  /-- The map on vertices is injective. -/
  injective : Function.Injective f
  /-- The vertices of the block other than its root are visited only during the block. -/
  lt_of_apply_eq (w : W) (p : ℕ) : w ≠ c' 0 → p ≤ N → c p = f w →
    a < p ∧ p < a + M

/-- The map from the cut graph of a block to the cut graph of the whole contour: the
right boundary of the block is sent to the vertices of the first positions with the same
labels after the block. -/
noncomputable def blockMap (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (M a : ℕ) (f : W → V) :
    W ⊕ ℕ → V ⊕ ℕ :=
  Sum.elim (fun w => .inl (f w)) fun r => cutVertex c N
    (sInf {p | a + M ≤ p ∧ cutLabelAt c N ℓ p = ℓ (c (a + M)) - r - 1})

namespace IsContourBlock

variable {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ} {c' : ℕ → W} {M a : ℕ} {f : W → V}

/-- A block of a block is a block. -/
theorem trans {c'' : ℕ → X} {K b : ℕ} {g : X → W}
    (hf : IsContourBlock c N c' M a f) (hg : IsContourBlock c' M c'' K b g) :
    IsContourBlock c N c'' K (a + b) (f ∘ g) where
  add_le := by
    have hM := hg.add_le
    have hN := hf.add_le
    omega
  apply_add p hp := by
    have hM := hg.add_le
    rw [add_assoc, hf.apply_add (b + p) (by omega), hg.apply_add p hp]
    rfl
  injective := hf.injective.comp hg.injective
  lt_of_apply_eq w p hw hpN hp := by
    have hgw : g w ≠ c' 0 := by
      intro hgw
      have hzero : c' 0 = g w := by rw [hgw]
      have := (hg.lt_of_apply_eq w 0 hw (by omega) hzero).1
      omega
    have hp' := hf.lt_of_apply_eq (g w) p hgw hpN hp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp'.1.le
    have hqM : q ≤ M := by omega
    have hq : c' q = g w := by
      apply hf.injective
      rw [← hf.apply_add q hqM]
      simpa [add_comm] using hp
    have hq' := hg.lt_of_apply_eq w q hw hqM hq
    constructor <;> omega

private noncomputable def firstLe (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (p : ℕ) (q : ℤ) :
    ℕ :=
  sInf {k | p ≤ k ∧ cutLabelAt c N ℓ k ≤ q}

private lemma exists_ge_and_cutLabelAt_le (h : IsLabelledContour c N ℓ) (p : ℕ) (q : ℤ) :
    ∃ k, p ≤ k ∧ cutLabelAt c N ℓ k ≤ q := by
  let r := (ℓ (c 0) - q).toNat
  have hr : ℓ (c 0) - q ≤ (r : ℤ) := Int.self_le_toNat _
  refine ⟨p + N + r, by omega, ?_⟩
  have heq : p + N + r = N + (p + r) := by omega
  rw [heq, h.cutLabelAt_add]
  push_cast
  omega

private lemma firstLe_mem (h : IsLabelledContour c N ℓ) (p : ℕ) (q : ℤ) :
    p ≤ firstLe c N ℓ p q ∧ cutLabelAt c N ℓ (firstLe c N ℓ p q) ≤ q := by
  exact Nat.sInf_mem (exists_ge_and_cutLabelAt_le h p q)

private lemma firstLe_le (_h : IsLabelledContour c N ℓ) {p k : ℕ} {q : ℤ}
    (hp : p ≤ k) (hk : cutLabelAt c N ℓ k ≤ q) : firstLe c N ℓ p q ≤ k := by
  exact Nat.sInf_le ⟨hp, hk⟩

private lemma lt_cutLabelAt_of_lt_firstLe (_h : IsLabelledContour c N ℓ)
    {p k : ℕ} {q : ℤ} (hp : p ≤ k) (hk : k < firstLe c N ℓ p q) :
    q < cutLabelAt c N ℓ k := by
  exact not_le.mp (fun hle => Nat.notMem_of_lt_sInf hk ⟨hp, hle⟩)

private lemma cutLabelAt_firstLe (h : IsLabelledContour c N ℓ) {p : ℕ} {q : ℤ}
    (hq : q ≤ cutLabelAt c N ℓ p) : cutLabelAt c N ℓ (firstLe c N ℓ p q) = q := by
  obtain ⟨hp, hle⟩ := firstLe_mem h p q
  rcases eq_or_lt_of_le hp with heq | hlt
  · rw [← heq] at hle ⊢
    omega
  · have hpred : p ≤ firstLe c N ℓ p q - 1 := by omega
    have hgt := lt_cutLabelAt_of_lt_firstLe h (q := q) hpred (by omega)
    have hstep := h.sub_one_le_cutLabelAt (firstLe c N ℓ p q - 1)
    have hsucc : firstLe c N ℓ p q - 1 + 1 = firstLe c N ℓ p q := by omega
    rw [hsucc] at hstep
    omega

private lemma firstLe_eq_of (h : IsLabelledContour c N ℓ) {p j : ℕ} {q : ℤ}
    (hp : p ≤ j) (hj : cutLabelAt c N ℓ j ≤ q)
    (hmin : ∀ k, p ≤ k → k < j → q < cutLabelAt c N ℓ k) :
    firstLe c N ℓ p q = j := by
  apply le_antisymm (firstLe_le h hp hj)
  by_contra hnot
  have hlt : firstLe c N ℓ p q < j := by omega
  have hgt := hmin _ (firstLe_mem h p q).1 hlt
  have hle := (firstLe_mem h p q).2
  omega

private lemma firstLe_mono (h : IsLabelledContour c N ℓ) {p : ℕ} {q q' : ℤ}
    (hqq : q' ≤ q) : firstLe c N ℓ p q ≤ firstLe c N ℓ p q' := by
  obtain ⟨hp, hq'⟩ := firstLe_mem h p q'
  exact firstLe_le h hp (by omega)

private lemma isCutArc_firstLe (h : IsLabelledContour c N ℓ) (p : ℕ) :
    IsCutArc c N ℓ p (firstLe c N ℓ p (cutLabelAt c N ℓ p - 1)) := by
  have hlabel := cutLabelAt_firstLe h (p := p)
    (q := cutLabelAt c N ℓ p - 1) (by omega)
  have hlt : p < firstLe c N ℓ p (cutLabelAt c N ℓ p - 1) := by
    by_contra hnot
    have heq : firstLe c N ℓ p (cutLabelAt c N ℓ p - 1) = p := by
      exact Nat.le_antisymm (by omega) (firstLe_mem h p _).1
    rw [heq] at hlabel
    omega
  refine ⟨hlt, by omega, fun k hpk hk => ?_⟩
  have := lt_cutLabelAt_of_lt_firstLe h hpk hk
  omega

private lemma firstLe_of_isCutArc (h : IsLabelledContour c N ℓ) {i j : ℕ}
    (hij : IsCutArc c N ℓ i j) :
    firstLe c N ℓ i (cutLabelAt c N ℓ i - 1) = j := by
  apply firstLe_eq_of h hij.1.le (by rw [hij.2.1])
  intro k hik hkj
  have := hij.2.2 k hik hkj
  omega

private noncomputable def afterPos (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (M a r : ℕ) :
    ℕ :=
  firstLe c N ℓ (a + M) (ℓ (c (a + M)) - (r : ℤ))

private lemma afterPos_ge (h : IsLabelledContour c N ℓ) (M a r : ℕ) :
    a + M ≤ afterPos c N ℓ M a r :=
  (firstLe_mem h _ _).1

private lemma cutLabelAt_afterPos (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (r : ℕ) :
    cutLabelAt c N ℓ (afterPos c N ℓ M a r) = ℓ (c (a + M)) - (r : ℤ) := by
  apply cutLabelAt_firstLe h
  rw [cutLabelAt_of_le c N ℓ hf.add_le]
  omega

private lemma lt_cutLabelAt_of_lt_afterPos (h : IsLabelledContour c N ℓ)
    {M a k r : ℕ} (hk : a + M ≤ k) (hkr : k < afterPos c N ℓ M a r) :
    ℓ (c (a + M)) - (r : ℤ) < cutLabelAt c N ℓ k :=
  lt_cutLabelAt_of_lt_firstLe h hk hkr

private lemma afterPos_zero (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) :
    afterPos c N ℓ M a 0 = a + M := by
  apply Nat.le_antisymm
  · apply firstLe_le h le_rfl
    rw [cutLabelAt_of_le c N ℓ hf.add_le]
    simp only [Nat.cast_zero, sub_zero]
    exact le_rfl
  · exact afterPos_ge h M a 0

private lemma afterPos_mono (h : IsLabelledContour c N ℓ) {M a r s : ℕ}
    (hrs : r ≤ s) : afterPos c N ℓ M a r ≤ afterPos c N ℓ M a s := by
  apply firstLe_mono h
  omega

private lemma afterPos_lt (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) {r s : ℕ} (hrs : r < s) :
    afterPos c N ℓ M a r < afterPos c N ℓ M a s := by
  apply lt_of_le_of_ne (afterPos_mono h hrs.le)
  intro heq
  have hr := cutLabelAt_afterPos h hf r
  have hs := cutLabelAt_afterPos h hf s
  rw [heq] at hr
  omega

private lemma isCutArc_afterPos (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (r : ℕ) :
    IsCutArc c N ℓ (afterPos c N ℓ M a r) (afterPos c N ℓ M a (r + 1)) := by
  refine ⟨afterPos_lt h hf (Nat.lt_succ_self r), ?_, ?_⟩
  · rw [cutLabelAt_afterPos h hf, cutLabelAt_afterPos h hf]
    push_cast
    omega
  · intro k hrk hkr
    have hgt := lt_cutLabelAt_of_lt_afterPos h
      ((afterPos_ge h M a r).trans hrk) hkr
    rw [cutLabelAt_afterPos h hf]
    push_cast at hgt
    omega

private lemma firstLe_eq_sInf (h : IsLabelledContour c N ℓ) {p : ℕ} {q : ℤ}
    (hq : q ≤ cutLabelAt c N ℓ p) :
    firstLe c N ℓ p q = sInf {k | p ≤ k ∧ cutLabelAt c N ℓ k = q} := by
  have hmem : p ≤ firstLe c N ℓ p q ∧
      cutLabelAt c N ℓ (firstLe c N ℓ p q) = q :=
    ⟨(firstLe_mem h p q).1, cutLabelAt_firstLe h hq⟩
  have hne : {k | p ≤ k ∧ cutLabelAt c N ℓ k = q}.Nonempty := ⟨_, hmem⟩
  apply le_antisymm
  · obtain ⟨hp, hk⟩ := Nat.sInf_mem hne
    exact firstLe_le h hp hk.le
  · exact Nat.sInf_le hmem

private lemma blockMap_inr (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (r : ℕ) :
    blockMap c N ℓ M a f (.inr r) = cutVertex c N (afterPos c N ℓ M a (r + 1)) := by
  have hq : ℓ (c (a + M)) - (r : ℤ) - 1 ≤ cutLabelAt c N ℓ (a + M) := by
    rw [cutLabelAt_of_le c N ℓ hf.add_le]
    omega
  unfold blockMap afterPos
  simp only [Sum.elim_inr]
  rw [← firstLe_eq_sInf h hq]
  congr 2
  push_cast
  omega

private lemma blockMap_cutRight (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (r : ℕ) :
    blockMap c N ℓ M a f (cutRight c' M r) =
      cutVertex c N (afterPos c N ℓ M a r) := by
  cases r with
  | zero =>
      rw [cutRight_zero, afterPos_zero h hf]
      change (.inl (f (c' M)) : V ⊕ ℕ) = cutVertex c N (a + M)
      rw [cutVertex_of_le c N hf.add_le, hf.apply_add M le_rfl]
  | succ r =>
      rw [cutRight_add_one, blockMap_inr h hf]

private lemma root_label (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f)) : (ℓ ∘ f) (c' 0) = ℓ (c (a + M)) := by
  rw [hf.apply_add M le_rfl, h'.last]
  rfl

/-- The map from the cut graph of a block preserves the labels. -/
theorem cutLabel_blockMap (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (h' : IsLabelledContour c' M (ℓ ∘ f))
    (x : W ⊕ ℕ) :
    cutLabel c ℓ (blockMap c N ℓ M a f x) = cutLabel c' (ℓ ∘ f) x := by
  cases x with
  | inl w => rfl
  | inr r =>
      rw [blockMap_inr h hf]
      change cutLabelAt c N ℓ (afterPos c N ℓ M a (r + 1)) =
        (ℓ ∘ f) (c' 0) - (r : ℤ) - 1
      rw [cutLabelAt_afterPos h hf, root_label hf h']
      push_cast
      omega

private lemma cutLabelAt_apply_add (hf : IsContourBlock c N c' M a f) {p : ℕ}
    (hp : p ≤ M) : cutLabelAt c N ℓ (a + p) = cutLabelAt c' M (ℓ ∘ f) p := by
  rw [cutLabelAt_of_le c N ℓ (by have := hf.add_le; omega),
    cutLabelAt_of_le c' M (ℓ ∘ f) hp, hf.apply_add p hp]
  rfl

private lemma cutLabelAt_block_of_gt (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f)) {i : ℕ} (hi : M < i) :
    cutLabelAt c' M (ℓ ∘ f) i = ℓ (c (a + M)) - ((i - M : ℕ) : ℤ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  rw [h'.cutLabelAt_add, root_label hf h']
  congr 1
  omega

private noncomputable def blockPos (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (M a i : ℕ) :
    ℕ :=
  if i ≤ M then a + i else afterPos c N ℓ M a (i - M)

private lemma blockPos_of_le (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) {M a i : ℕ}
    (hi : i ≤ M) : blockPos c N ℓ M a i = a + i := by
  simp [blockPos, hi]

private lemma blockPos_of_gt (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) {M a i : ℕ}
    (hi : M < i) : blockPos c N ℓ M a i = afterPos c N ℓ M a (i - M) := by
  simp [blockPos, Nat.not_le.mpr hi]

private lemma cutVertex_blockPos (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (i : ℕ) :
    cutVertex c N (blockPos c N ℓ M a i) =
      blockMap c N ℓ M a f (cutVertex c' M i) := by
  by_cases hi : i ≤ M
  · rw [blockPos_of_le c N ℓ hi, cutVertex_of_le c N (by have := hf.add_le; omega),
      cutVertex_of_le c' M hi]
    change (.inl (c (a + i)) : V ⊕ ℕ) = .inl (f (c' i))
    rw [hf.apply_add i hi]
  · have hi' : M < i := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi'.le
    cases r with
    | zero => omega
    | succ r =>
        rw [show M + (r + 1) = M + r + 1 by omega, cutVertex_add_add_one,
          blockMap_inr h hf, blockPos_of_gt c N ℓ (by omega)]
        congr 2
        omega

private lemma isCutArc_blockPos (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (h' : IsLabelledContour c' M (ℓ ∘ f))
    {i j : ℕ} (hij : IsCutArc c' M (ℓ ∘ f) i j) :
    IsCutArc c N ℓ (blockPos c N ℓ M a i) (blockPos c N ℓ M a j) := by
  by_cases hjM : j ≤ M
  · have hiM : i ≤ M := by have := hij.1; omega
    rw [blockPos_of_le c N ℓ hiM, blockPos_of_le c N ℓ hjM]
    refine ⟨by have := hij.1; omega, ?_, ?_⟩
    · rw [cutLabelAt_apply_add hf hiM, cutLabelAt_apply_add hf hjM]
      exact hij.2.1
    · intro k hik hkj
      let p := k - a
      have hip : i ≤ p := by dsimp [p]; omega
      have hpj : p < j := by dsimp [p]; omega
      have hpM : p ≤ M := by omega
      have heq : a + p = k := by dsimp [p]; omega
      rw [← heq, cutLabelAt_apply_add hf hiM, cutLabelAt_apply_add hf hpM]
      exact hij.2.2 p hip hpj
  · have hjM' : M < j := by omega
    by_cases hiM : i ≤ M
    · rw [blockPos_of_le c N ℓ hiM, blockPos_of_gt c N ℓ hjM']
      have hjlabel := cutLabelAt_block_of_gt hf h' hjM'
      have hilabel := cutLabelAt_apply_add (ℓ := ℓ) hf hiM
      have htarget := hij.2.1
      rw [hjlabel] at htarget
      have hstart : cutLabelAt c N ℓ (a + i) =
          ℓ (c (a + M)) - ((j - M : ℕ) : ℤ) + 1 := by
        rw [hilabel]
        omega
      have hzero : afterPos c N ℓ M a 0 < afterPos c N ℓ M a (j - M) :=
        afterPos_lt h hf (by omega)
      rw [afterPos_zero h hf] at hzero
      refine ⟨by have := hij.1; omega, ?_, ?_⟩
      · rw [cutLabelAt_afterPos h hf, hstart]
        omega
      · intro k hik hkj
        by_cases hkM : k ≤ a + M
        · let p := k - a
          have hip : i ≤ p := by dsimp [p]; omega
          have hpj : p < j := by dsimp [p]; omega
          have hpM : p ≤ M := by omega
          have heq : a + p = k := by dsimp [p]; omega
          rw [← heq, cutLabelAt_apply_add hf hiM, cutLabelAt_apply_add hf hpM]
          exact hij.2.2 p hip hpj
        · have hgt := lt_cutLabelAt_of_lt_afterPos h (by omega) hkj
          rw [hstart]
          omega
    · have hiM' : M < i := by omega
      rw [blockPos_of_gt c N ℓ hiM', blockPos_of_gt c N ℓ hjM']
      have hilabel := cutLabelAt_block_of_gt hf h' hiM'
      have hjlabel := cutLabelAt_block_of_gt hf h' hjM'
      have htarget := hij.2.1
      rw [hilabel, hjlabel] at htarget
      have hjr : j - M = (i - M) + 1 := by omega
      rw [hjr]
      exact isCutArc_afterPos h hf (i - M)

/-- **The cut graph of a block maps to the cut graph of the whole contour.** -/
theorem adj_blockMap (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (h' : IsLabelledContour c' M (ℓ ∘ f))
    {x y : W ⊕ ℕ} (hxy : (cutGraph c' M (ℓ ∘ f)).Adj x y) :
    (cutGraph c N ℓ).Adj (blockMap c N ℓ M a f x) (blockMap c N ℓ M a f y) := by
  obtain ⟨i, j, hij, hend⟩ := hxy
  refine ⟨blockPos c N ℓ M a i, blockPos c N ℓ M a j,
    isCutArc_blockPos h hf h' hij, ?_⟩
  rcases hend with ⟨hix, hjy⟩ | ⟨hiy, hjx⟩
  · exact Or.inl ⟨by rw [cutVertex_blockPos h hf, hix],
      by rw [cutVertex_blockPos h hf, hjy]⟩
  · exact Or.inr ⟨by rw [cutVertex_blockPos h hf, hiy],
      by rw [cutVertex_blockPos h hf, hjx]⟩

private def IsInner (c' : ℕ → W) (f : W → V) (y : V ⊕ ℕ) : Prop :=
  ∃ w, w ≠ c' 0 ∧ y = .inl (f w)

private def IsBefore (c : ℕ → V) (N a : ℕ) (y : V ⊕ ℕ) : Prop :=
  ∀ p, cutVertex c N p = y → p < a

private def IsAfter (c : ℕ → V) (N M a : ℕ) (y : V ⊕ ℕ) : Prop :=
  ∀ p, cutVertex c N p = y → a + M < p

private lemma exists_cutVertex (h : IsLabelledContour c N ℓ) (y : V ⊕ ℕ) :
    ∃ p, cutVertex c N p = y := by
  cases y with
  | inl v =>
      obtain ⟨p, hp, hcp⟩ := h.exists_eq v
      exact ⟨p, by rw [cutVertex_of_le c N hp, hcp]⟩
  | inr r => exact ⟨N + r + 1, cutVertex_add_add_one c N r⟩

private lemma positions_of_inner (hf : IsContourBlock c N c' M a f) {y : V ⊕ ℕ}
    (hy : IsInner c' f y) {p : ℕ} (hp : cutVertex c N p = y) : a < p ∧ p < a + M := by
  obtain ⟨w, hw, rfl⟩ := hy
  by_cases hpN : p ≤ N
  · rw [cutVertex_of_le c N hpN] at hp
    exact hf.lt_of_apply_eq w p hw hpN (Sum.inl.inj hp)
  · simp [cutVertex, Nat.not_le.mpr (by omega : N < p)] at hp

private lemma cutVertex_root (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f)) :
    cutVertex c N a = cutVertex c N (a + M) := by
  have haN : a ≤ N := by have := hf.add_le; omega
  rw [cutVertex_of_le c N haN, cutVertex_of_le c N hf.add_le]
  congr 1
  calc
    c a = f (c' 0) := by simpa using hf.apply_add 0 (by omega)
    _ = f (c' M) := by rw [h'.last]
    _ = c (a + M) := (hf.apply_add M le_rfl).symm

private lemma outside_of_not_inner (_h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (h' : IsLabelledContour c' M (ℓ ∘ f))
    {s : List (V ⊕ ℕ)} {y : V ⊕ ℕ} (hy : y ∈ s) (hni : ¬IsInner c' f y)
    (hz : ∀ p q, p ≤ a → a + M ≤ q → cutVertex c N p = cutVertex c N q →
      cutVertex c N p ∉ s) {q : ℕ} (hq : cutVertex c N q = y) :
    q < a ∨ a + M < q := by
  by_cases hqa : q < a
  · exact Or.inl hqa
  · by_cases hqM : a + M < q
    · exact Or.inr hqM
    · exfalso
      have hqN : q ≤ N := by have := hf.add_le; omega
      let r := q - a
      have hrM : r ≤ M := by dsimp [r]; omega
      have hqr : a + r = q := by dsimp [r]; omega
      have hr0 : c' r = c' 0 := by
        by_contra hr0
        apply hni
        refine ⟨c' r, hr0, ?_⟩
        rw [← hq, cutVertex_of_le c N hqN, ← hqr, hf.apply_add r hrM]
      have hca : c a = c q := by
        calc
          c a = f (c' 0) := by simpa using hf.apply_add 0 (by omega)
          _ = f (c' r) := by rw [hr0]
          _ = c (a + r) := (hf.apply_add r hrM).symm
          _ = c q := by rw [hqr]
      have haN : a ≤ N := by omega
      apply hz a (a + M) le_rfl le_rfl (cutVertex_root hf h')
      rw [cutVertex_of_le c N haN, hca]
      rw [cutVertex_of_le c N hqN] at hq
      rw [hq]
      exact hy

private lemma inner_or_before_or_after (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (h' : IsLabelledContour c' M (ℓ ∘ f))
    {s : List (V ⊕ ℕ)} {y : V ⊕ ℕ} (hy : y ∈ s)
    (hz : ∀ p q, p ≤ a → a + M ≤ q → cutVertex c N p = cutVertex c N q →
      cutVertex c N p ∉ s) :
    IsInner c' f y ∨ IsBefore c N a y ∨ IsAfter c N M a y := by
  by_cases hi : IsInner c' f y
  · exact Or.inl hi
  · obtain ⟨p, hp⟩ := exists_cutVertex h y
    have hout : ∀ {q : ℕ}, cutVertex c N q = y → q < a ∨ a + M < q :=
      fun {q} hq => outside_of_not_inner h hf h' hy hi hz hq
    rcases hout hp with hpa | hpM
    · refine Or.inr (Or.inl ?_)
      intro q hq
      rcases hout hq with hqa | hqM
      · exact hqa
      · exfalso
        exact hz p q (by omega) (by omega) (hp.trans hq.symm) (hp.symm ▸ hy)
    · refine Or.inr (Or.inr ?_)
      intro q hq
      rcases hout hq with hqa | hqM
      · exfalso
        exact hz q p (by omega) (by omega) (hq.trans hp.symm) (hq.symm ▸ hy)
      · exact hqM

private lemma not_adj_before_after (_h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) {s : List (V ⊕ ℕ)} {x y : V ⊕ ℕ}
    (hx : IsBefore c N a x) (hy : IsAfter c N M a y) (hxs : x ∈ s)
    (hlow : ∀ p < a, cutVertex c N p ∈ s →
      ∃ k, a ≤ k ∧ k ≤ a + M ∧ ℓ (c k) < ℓ (c p)) :
    ¬(cutGraph c N ℓ).Adj x y := by
  rintro ⟨i, j, hij, hend⟩
  rcases hend with ⟨hix, hjy⟩ | ⟨hiy, hjx⟩
  · have hia := hx i hix
    have hjM := hy j hjy
    obtain ⟨k, hak, hkM, hklow⟩ := hlow i hia (hix ▸ hxs)
    have hle := hij.2.2 k (by omega) (by omega)
    have hiN : i ≤ N := by have := hf.add_le; omega
    have hkN : k ≤ N := by have := hf.add_le; omega
    rw [cutLabelAt_of_le c N ℓ hiN, cutLabelAt_of_le c N ℓ hkN] at hle
    omega
  · have hiM := hy i hiy
    have hja := hx j hjx
    have := hij.1
    omega

private noncomputable def innerWitness (c' : ℕ → W) (f : W → V) (y : V ⊕ ℕ) : W := by
  classical
  exact if hy : IsInner c' f y then Classical.choose hy else c' 0

private lemma innerWitness_ne {y : V ⊕ ℕ} (hy : IsInner c' f y) :
    innerWitness c' f y ≠ c' 0 := by
  rw [innerWitness, dite_eq_left hy]
  exact (Classical.choose_spec hy).1

private lemma innerWitness_spec {y : V ⊕ ℕ} (hy : IsInner c' f y) :
    y = .inl (f (innerWitness c' f y)) := by
  rw [innerWitness, dite_eq_left hy]
  exact (Classical.choose_spec hy).2

private lemma innerVertex_eq_cutVertex (hf : IsContourBlock c N c' M a f)
    {y : V ⊕ ℕ} (hy : IsInner c' f y) {p : ℕ} (hp : cutVertex c N p = y) :
    cutVertex c' M (p - a) = .inl (innerWitness c' f y) := by
  have hp' := positions_of_inner hf hy hp
  have hpM : p - a ≤ M := by omega
  have hap : a + (p - a) = p := by omega
  have hpN : p ≤ N := by have := hf.add_le; omega
  rw [cutVertex_of_le c N hpN, ← hap, hf.apply_add (p - a) hpM] at hp
  have heq : c' (p - a) = innerWitness c' f y := by
    apply hf.injective
    exact Sum.inl.inj (hp.trans (innerWitness_spec hy))
  rw [cutVertex_of_le c' M hpM, heq]

private lemma isCutArc_sub_block (hf : IsContourBlock c N c' M a f) {i j : ℕ}
    (hij : IsCutArc c N ℓ i j) (hai : a < i) (hjM : j < a + M) :
    IsCutArc c' M (ℓ ∘ f) (i - a) (j - a) := by
  have hiM : i - a ≤ M := by have := hij.1; omega
  have hjM' : j - a ≤ M := by omega
  have hia : a + (i - a) = i := by omega
  have hja : a + (j - a) = j := by have := hij.1; omega
  refine ⟨by have := hij.1; omega, ?_, ?_⟩
  · rw [← cutLabelAt_apply_add (ℓ := ℓ) hf hiM,
      ← cutLabelAt_apply_add (ℓ := ℓ) hf hjM', hia, hja]
    exact hij.2.1
  · intro k hik hkj
    have hkM : k ≤ M := by omega
    rw [← cutLabelAt_apply_add (ℓ := ℓ) hf hiM,
      ← cutLabelAt_apply_add (ℓ := ℓ) hf hkM, hia]
    apply hij.2.2 (a + k) <;> omega

private lemma adj_innerWitness (hf : IsContourBlock c N c' M a f) {x y : V ⊕ ℕ}
    (hx : IsInner c' f x) (hy : IsInner c' f y) (hxy : (cutGraph c N ℓ).Adj x y) :
    (cutGraph c' M (ℓ ∘ f)).Adj (.inl (innerWitness c' f x))
      (.inl (innerWitness c' f y)) := by
  obtain ⟨i, j, hij, hend⟩ := hxy
  rcases hend with ⟨hix, hjy⟩ | ⟨hiy, hjx⟩
  · have hi := positions_of_inner hf hx hix
    have hj := positions_of_inner hf hy hjy
    refine ⟨i - a, j - a, isCutArc_sub_block hf hij hi.1 hj.2, Or.inl ⟨?_, ?_⟩⟩
    · exact innerVertex_eq_cutVertex hf hx hix
    · exact innerVertex_eq_cutVertex hf hy hjy
  · have hi := positions_of_inner hf hy hiy
    have hj := positions_of_inner hf hx hjx
    refine ⟨i - a, j - a, isCutArc_sub_block hf hij hi.1 hj.2, Or.inr ⟨?_, ?_⟩⟩
    · exact innerVertex_eq_cutVertex hf hy hiy
    · exact innerVertex_eq_cutVertex hf hx hjx

private lemma exists_walk_of_sequence {U : Type*} {G : SimpleGraph U} (b : ℕ → U)
    (n : ℕ) (hb : ∀ k < n, G.Adj (b k) (b (k + 1))) :
    ∃ p : G.Walk (b 0) (b n), p.length = n := by
  induction n generalizing b with
  | zero => exact ⟨.nil, rfl⟩
  | succ n ih =>
      obtain ⟨p, hp⟩ := ih (fun k => b (k + 1)) (fun k hk => by
        simpa only [Nat.add_assoc, Nat.reduceAdd] using hb (k + 1) (by omega))
      refine ⟨p.cons (hb 0 (by omega)), ?_⟩
      simp [hp]

private lemma isAfter_of_position (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (h' : IsLabelledContour c' M (ℓ ∘ f))
    {s : List (V ⊕ ℕ)} {y : V ⊕ ℕ} (hy : y ∈ s)
    (hz : ∀ p q, p ≤ a → a + M ≤ q → cutVertex c N p = cutVertex c N q →
      cutVertex c N p ∉ s) {p : ℕ} (hp : cutVertex c N p = y) (hpM : a + M < p) :
    IsAfter c N M a y := by
  rcases inner_or_before_or_after h hf h' hy hz with hi | hb | ha
  · have := positions_of_inner hf hi hp
    omega
  · have := hb p hp
    omega
  · exact ha

private lemma isBefore_of_position (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (h' : IsLabelledContour c' M (ℓ ∘ f))
    {s : List (V ⊕ ℕ)} {y : V ⊕ ℕ} (hy : y ∈ s)
    (hz : ∀ p q, p ≤ a → a + M ≤ q → cutVertex c N p = cutVertex c N q →
      cutVertex c N p ∉ s) {p : ℕ} (hp : cutVertex c N p = y) (hpa : p < a) :
    IsBefore c N a y := by
  rcases inner_or_before_or_after h hf h' hy hz with hi | hb | ha
  · have := positions_of_inner hf hi hp
    omega
  · exact hb
  · have := ha p hp
    omega

private lemma entry_data (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (h' : IsLabelledContour c' M (ℓ ∘ f))
    {x y : V ⊕ ℕ} (hx : IsAfter c N M a x) (hy : IsInner c' f y)
    (hxy : (cutGraph c N ℓ).Adj x y) :
    ∃ r i, 1 ≤ r ∧ a < i ∧ i < a + M ∧
      x = cutVertex c N (afterPos c N ℓ M a r) ∧
      IsCutArc c' M (ℓ ∘ f) (i - a) (M + r) ∧
      cutVertex c' M (i - a) = .inl (innerWitness c' f y) := by
  obtain ⟨i, j, hij, hend⟩ := hxy
  rcases hend with ⟨hix, hjy⟩ | ⟨hiy, hjx⟩
  · have hiM := hx i hix
    have hj := positions_of_inner hf hy hjy
    have := hij.1
    omega
  · have hi := positions_of_inner hf hy hiy
    have hjM := hx j hjx
    have hle := hij.2.2 (a + M) (by omega) (by omega)
    rw [cutLabelAt_of_le c N ℓ hf.add_le] at hle
    let d : ℤ := ℓ (c (a + M)) - cutLabelAt c N ℓ i + 1
    let r := d.toNat
    have hd : 0 < d := by dsimp [d]; omega
    have hrZ : (r : ℤ) = d := by
      dsimp [r]
      exact Int.toNat_of_nonneg hd.le
    have hr : 1 ≤ r := by omega
    have hjlabel : cutLabelAt c N ℓ j = ℓ (c (a + M)) - (r : ℤ) := by
      have ht := hij.2.1
      dsimp [d] at hrZ
      omega
    have hjq : j = afterPos c N ℓ M a r := by
      symm
      apply firstLe_eq_of h (by omega) (by rw [hjlabel])
      intro k hkM hkj
      have hmin := hij.2.2 k (by omega) hkj
      have ht := hij.2.1
      omega
    have hiM : i - a ≤ M := by omega
    have hia : a + (i - a) = i := by omega
    have hilabel : cutLabelAt c' M (ℓ ∘ f) (i - a) = cutLabelAt c N ℓ i := by
      rw [← cutLabelAt_apply_add (ℓ := ℓ) hf hiM, hia]
    refine ⟨r, i, hr, hi.1, hi.2, ?_, ?_, innerVertex_eq_cutVertex hf hy hiy⟩
    · rw [← hjq]
      exact hjx.symm
    · refine ⟨by omega, ?_, ?_⟩
      · rw [h'.cutLabelAt_add, root_label hf h', hilabel]
        have ht := hij.2.1
        omega
      · intro k hik hkr
        by_cases hkM : k ≤ M
        · rw [hilabel, ← cutLabelAt_apply_add (ℓ := ℓ) hf hkM]
          apply hij.2.2 (a + k) <;> omega
        · have hkgt : M < k := by omega
          rw [hilabel, cutLabelAt_block_of_gt hf h' hkgt]
          dsimp [d] at hrZ
          have ht := hij.2.1
          omega

private lemma exit_data (_h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (h' : IsLabelledContour c' M (ℓ ∘ f))
    {x y : V ⊕ ℕ} (hx : IsInner c' f x) (hy : IsBefore c N a y)
    (hxy : (cutGraph c N ℓ).Adj x y) :
    ∃ r, 1 ≤ r ∧ cutLeft c' M (ℓ ∘ f) r = .inl (innerWitness c' f x) := by
  obtain ⟨i, j, hij, hend⟩ := hxy
  rcases hend with ⟨hix, hjy⟩ | ⟨hiy, hjx⟩
  · have hi := positions_of_inner hf hx hix
    have hja := hy j hjy
    have := hij.1
    omega
  · have hia := hy i hiy
    have hj := positions_of_inner hf hx hjx
    have haN : a ≤ N := by have := hf.add_le; omega
    have hle := hij.2.2 a (by omega) (by omega)
    rw [cutLabelAt_of_le c N ℓ haN] at hle
    have hca : c a = c (a + M) := by
      calc
        c a = f (c' 0) := by simpa using hf.apply_add 0 (by omega)
        _ = f (c' M) := by rw [h'.last]
        _ = c (a + M) := (hf.apply_add M le_rfl).symm
    rw [hca] at hle
    let d : ℤ := ℓ (c (a + M)) - cutLabelAt c N ℓ j
    let r := d.toNat
    have hd : 0 < d := by
      have ht := hij.2.1
      dsimp [d]
      omega
    have hrZ : (r : ℤ) = d := by
      dsimp [r]
      exact Int.toNat_of_nonneg hd.le
    have hr : 1 ≤ r := by omega
    have hjlabel : cutLabelAt c N ℓ j = ℓ (c (a + M)) - (r : ℤ) := by
      dsimp [d] at hrZ
      omega
    have hjM : j - a ≤ M := by omega
    have hja : a + (j - a) = j := by omega
    have hjlabel' : cutLabelAt c' M (ℓ ∘ f) (j - a) = cutLabelAt c N ℓ j := by
      rw [← cutLabelAt_apply_add (ℓ := ℓ) hf hjM, hja]
    have hmem : cutLabelAt c' M (ℓ ∘ f) (j - a) =
        (ℓ ∘ f) (c' 0) - (r : ℤ) := by
      rw [hjlabel', root_label hf h', hjlabel]
    have hne : {p | cutLabelAt c' M (ℓ ∘ f) p =
        (ℓ ∘ f) (c' 0) - (r : ℤ)}.Nonempty := ⟨j - a, hmem⟩
    have heq : sInf {p | cutLabelAt c' M (ℓ ∘ f) p =
        (ℓ ∘ f) (c' 0) - (r : ℤ)} = j - a := by
      apply le_antisymm (Nat.sInf_le hmem)
      by_contra hnot
      have hlt : sInf {p | cutLabelAt c' M (ℓ ∘ f) p =
          (ℓ ∘ f) (c' 0) - (r : ℤ)} < j - a := by omega
      have hp := Nat.sInf_mem hne
      have hpM : sInf {p | cutLabelAt c' M (ℓ ∘ f) p =
          (ℓ ∘ f) (c' 0) - (r : ℤ)} ≤ M := by omega
      have hlow := hij.2.2 (a + sInf {p | cutLabelAt c' M (ℓ ∘ f) p =
        (ℓ ∘ f) (c' 0) - (r : ℤ)}) (by omega) (by omega)
      rw [cutLabelAt_apply_add (ℓ := ℓ) hf hpM, hp] at hlow
      have ht := hij.2.1
      have hroot := root_label hf h'
      omega
    refine ⟨r, hr, ?_⟩
    unfold cutLeft
    rw [heq]
    exact innerVertex_eq_cutVertex hf hx hjx

/-- **Crossing a block.** Let `ω` be a walk of the cut graph from a vertex visited
after the block to a vertex visited before the block. Suppose that `ω` meets no vertex
which is visited both before and after the block (ancestors of the block and its root),
and that the labels in the block go below the label of each vertex of `ω` that is visited
before the block. Then `ω` crosses the block: between two times `t' ≤ t''` it stays at
vertices of the block other than its root, it enters from the right boundary of the block,
it leaves from its left boundary, and this crossing is at least as long as the distance of
these two points in the cut graph of the block. -/
theorem exists_crossing (h : IsLabelledContour c N ℓ)
    (hf : IsContourBlock c N c' M a f) (h' : IsLabelledContour c' M (ℓ ∘ f))
    {x y : V ⊕ ℕ} (ω : (cutGraph c N ℓ).Walk x y)
    (hx : ∃ p, a + M < p ∧ cutVertex c N p = x) (hy : ∃ p < a, cutVertex c N p = y)
    (hz : ∀ p q, p ≤ a → a + M ≤ q → cutVertex c N p = cutVertex c N q →
      cutVertex c N p ∉ ω.support)
    (hlow : ∀ p < a, cutVertex c N p ∈ ω.support →
      ∃ k, a ≤ k ∧ k ≤ a + M ∧ ℓ (c k) < ℓ (c p)) :
    ∃ t' t'' r r' : ℕ, 1 ≤ t' ∧ t' ≤ t'' ∧ t'' < ω.length ∧ 1 ≤ r ∧ 1 ≤ r' ∧
      (∀ s, t' ≤ s → s ≤ t'' → ∃ w, w ≠ c' 0 ∧ ω.getVert s = .inl (f w)) ∧
      ω.getVert (t' - 1) = blockMap c N ℓ M a f (cutRight c' M r) ∧
      ω.getVert t'' = blockMap c N ℓ M a f (cutLeft c' M (ℓ ∘ f) r') ∧
      (cutGraph c' M (ℓ ∘ f)).dist (cutRight c' M r)
        (cutLeft c' M (ℓ ∘ f) r') ≤ t'' - t' + 1 := by
  classical
  obtain ⟨px, hpxM, hpx⟩ := hx
  obtain ⟨py, hpya, hpy⟩ := hy
  have hxAfter : IsAfter c N M a x :=
    isAfter_of_position h hf h' ω.start_mem_support hz hpx hpxM
  have hyBefore : IsBefore c N a y :=
    isBefore_of_position h hf h' ω.end_mem_support hz hpy hpya
  let P : ℕ → Prop := fun t => IsBefore c N a (ω.getVert t)
  have hPlength : P ω.length := by
    dsimp [P]
    rw [ω.getVert_length]
    exact hyBefore
  have hPexists : ∃ t, P t := ⟨ω.length, hPlength⟩
  let t₁ := Nat.find hPexists
  have ht₁ : IsBefore c N a (ω.getVert t₁) := Nat.find_spec hPexists
  have ht₁le : t₁ ≤ ω.length := Nat.find_min' hPexists hPlength
  have ht₁pos : 1 ≤ t₁ := by
    by_contra hnot
    have ht0 : t₁ = 0 := by omega
    rw [ht0, ω.getVert_zero] at ht₁
    have hbefore := ht₁ px hpx
    have hafter := hxAfter px hpx
    omega
  let t'' := t₁ - 1
  have ht₁eq : t'' + 1 = t₁ := by dsimp [t'']; omega
  have ht''lt : t'' < ω.length := by dsimp [t'']; omega
  have ht''not : ¬IsBefore c N a (ω.getVert t'') := by
    dsimp [t'']
    exact Nat.find_min hPexists (by omega)
  have ht''inner : IsInner c' f (ω.getVert t'') := by
    rcases inner_or_before_or_after h hf h' (ω.getVert_mem_support t'') hz with
      hi | hb | ha
    · exact hi
    · exact (ht''not hb).elim
    · exfalso
      have hadj := ω.adj_getVert_succ ht''lt
      rw [ht₁eq] at hadj
      exact not_adj_before_after h hf ht₁ ha (ω.getVert_mem_support t₁) hlow hadj.symm
  let Q : ℕ → Prop := fun t => ∀ s, t ≤ s → s ≤ t'' → IsInner c' f (ω.getVert s)
  have hQt'' : Q t'' := by
    intro s hts hst
    have heq : s = t'' := by omega
    rwa [heq]
  have hQexists : ∃ t, Q t := ⟨t'', hQt''⟩
  let t' := Nat.find hQexists
  have ht'Q : Q t' := Nat.find_spec hQexists
  have ht'le : t' ≤ t'' := Nat.find_min' hQexists hQt''
  have ht'pos : 1 ≤ t' := by
    by_contra hnot
    have hi := ht'Q 0 (by omega) (by omega)
    rw [ω.getVert_zero] at hi
    have hp := positions_of_inner hf hi hpx
    omega
  have ht'prevInner : ¬IsInner c' f (ω.getVert (t' - 1)) := by
    intro hi
    have hnotQ := Nat.find_min hQexists (by omega : t' - 1 < t')
    apply hnotQ
    intro s hs hst
    by_cases heq : s = t' - 1
    · rwa [heq]
    · exact ht'Q s (by omega) hst
  have ht'prevBefore : ¬IsBefore c N a (ω.getVert (t' - 1)) := by
    exact Nat.find_min hPexists (by dsimp [t']; omega)
  have ht'prevAfter : IsAfter c N M a (ω.getVert (t' - 1)) := by
    rcases inner_or_before_or_after h hf h' (ω.getVert_mem_support (t' - 1)) hz with
      hi | hb | ha
    · exact (ht'prevInner hi).elim
    · exact (ht'prevBefore hb).elim
    · exact ha
  have ht'inner : IsInner c' f (ω.getVert t') := ht'Q t' le_rfl ht'le
  have hadjEntry := ω.adj_getVert_succ (i := t' - 1) (by omega)
  have ht'succ : t' - 1 + 1 = t' := by omega
  rw [ht'succ] at hadjEntry
  obtain ⟨r, i, hr, hai, hiM, hxentry, harc, hiVert⟩ :=
    entry_data h hf h' ht'prevAfter ht'inner hadjEntry
  have hentry : ω.getVert (t' - 1) = blockMap c N ℓ M a f (cutRight c' M r) := by
    rw [hxentry, blockMap_cutRight h hf]
  have hadjExit := ω.adj_getVert_succ ht''lt
  rw [ht₁eq] at hadjExit
  obtain ⟨r', hr', hleft⟩ := exit_data h hf h' ht''inner ht₁ hadjExit
  have hexit : ω.getVert t'' = blockMap c N ℓ M a f (cutLeft c' M (ℓ ∘ f) r') := by
    rw [hleft]
    exact innerWitness_spec ht''inner
  let n := t'' - t' + 1
  let b : ℕ → W ⊕ ℕ := fun k => if k = 0 then cutRight c' M r else
    .inl (innerWitness c' f (ω.getVert (t' - 1 + k)))
  have hb : ∀ k < n, (cutGraph c' M (ℓ ∘ f)).Adj (b k) (b (k + 1)) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst k
      have hadj : (cutGraph c' M (ℓ ∘ f)).Adj (cutVertex c' M (i - a))
          (cutRight c' M r) :=
        ⟨i - a, M + r, harc, Or.inl ⟨rfl, rfl⟩⟩
      rw [hiVert] at hadj
      simpa [b, ht'succ] using hadj.symm
    · let s := t' - 1 + k
      have hkn : k < t'' - t' + 1 := by simpa [n] using hk
      have hts : t' ≤ s := by dsimp [s]; omega
      have hst : s ≤ t'' := by dsimp [s]; omega
      have hs1t : s + 1 ≤ t'' := by dsimp [s]; omega
      have hadj := ω.adj_getVert_succ (i := s) (by omega)
      have hab := adj_innerWitness hf (ht'Q s hts hst)
        (ht'Q (s + 1) (by omega) hs1t) hadj
      simpa [b, hk0, s, Nat.add_assoc] using hab
  obtain ⟨p, hp⟩ := exists_walk_of_sequence b n hb
  have hb0 : b 0 = cutRight c' M r := by simp [b]
  have hn : 1 ≤ n := by dsimp [n]; omega
  have htime : t' - 1 + n = t'' := by dsimp [n]; omega
  have hbn : b n = cutLeft c' M (ℓ ∘ f) r' := by
    simp only [b, ite_eq_right (by omega : n ≠ 0), htime]
    exact hleft.symm
  have hd := SimpleGraph.dist_le (p.copy hb0 hbn)
  rw [SimpleGraph.Walk.length_copy, hp] at hd
  refine ⟨t', t'', r, r', ht'pos, ht'le, ht''lt, hr, hr', ?_, hentry, hexit, ?_⟩
  · intro s hts hst
    have hi := ht'Q s hts hst
    exact ⟨innerWitness c' f (ω.getVert s), innerWitness_ne hi, innerWitness_spec hi⟩
  · simpa [n] using hd

end IsContourBlock

end BrownianMap

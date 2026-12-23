/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CutGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Distances in the cut graph

This module proves connectivity, label Lipschitz bounds, boundary distances, distance
estimates, and the projection and root-distance theorems for the cut graph of a
labelled contour.
-/

@[expose] public section

namespace BrownianMap

namespace IsLabelledContour

variable {V : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}

private noncomputable def firstHit (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (p : ℕ) (q : ℤ) : ℕ :=
  sInf {k : ℕ | p ≤ k ∧ cutLabelAt c N ℓ k ≤ q}

private lemma firstHit_set_nonempty (h : IsLabelledContour c N ℓ) (p : ℕ) (q : ℤ) :
    ({k : ℕ | p ≤ k ∧ cutLabelAt c N ℓ k ≤ q}).Nonempty := by
  let r : ℕ := p + (ℓ (c 0) - q).toNat
  refine ⟨N + r, ?_, ?_⟩
  · omega
  · rw [h.cutLabelAt_add r]
    have h1 : ℓ (c 0) - q ≤ ((ℓ (c 0) - q).toNat : ℤ) := by omega
    have h2 : (r : ℤ) = (p : ℤ) + ((ℓ (c 0) - q).toNat : ℤ) := by
      simp [r]
    omega

private lemma firstHit_mem (h : IsLabelledContour c N ℓ) (p : ℕ) (q : ℤ) :
    p ≤ firstHit c N ℓ p q ∧ cutLabelAt c N ℓ (firstHit c N ℓ p q) ≤ q :=
  Nat.sInf_mem (firstHit_set_nonempty h p q)

private lemma firstHit_le (h : IsLabelledContour c N ℓ) (p : ℕ) (q : ℤ) :
    p ≤ firstHit c N ℓ p q := (firstHit_mem h p q).1

private lemma firstHit_min {p : ℕ} {q : ℤ} {k : ℕ}
    (hkp : p ≤ k) (hkq : cutLabelAt c N ℓ k ≤ q) : firstHit c N ℓ p q ≤ k :=
  Nat.sInf_le ⟨hkp, hkq⟩

private lemma firstHit_min_pos (_h : IsLabelledContour c N ℓ) {p : ℕ} {q : ℤ} {k : ℕ}
    (hkp : p ≤ k) (hlt : k < firstHit c N ℓ p q) : q < cutLabelAt c N ℓ k := by
  have hnot : ¬ (p ≤ k ∧ cutLabelAt c N ℓ k ≤ q) := by
    simpa using Nat.notMem_of_lt_sInf
      (s := {m : ℕ | p ≤ m ∧ cutLabelAt c N ℓ m ≤ q}) hlt
  have hnot' : p ≤ k → ¬ (cutLabelAt c N ℓ k ≤ q) := by
    simpa [not_and] using hnot
  exact not_le.1 (hnot' hkp)

private lemma firstHit_mono (h : IsLabelledContour c N ℓ) {p : ℕ} {q₁ q₂ : ℤ} (hq : q₁ ≤ q₂) :
    firstHit c N ℓ p q₂ ≤ firstHit c N ℓ p q₁ :=
  firstHit_min (p := p) (q := q₂) (k := firstHit c N ℓ p q₁)
    (firstHit_le h p q₁) (le_trans (firstHit_mem h p q₁).2 hq)

private lemma firstHit_comp (h : IsLabelledContour c N ℓ) {p : ℕ} {q₁ q₂ : ℤ} (hq : q₁ ≤ q₂) :
    firstHit c N ℓ (firstHit c N ℓ p q₂) q₁ = firstHit c N ℓ p q₁ := by
  refine le_antisymm ?_ ?_
  · exact firstHit_min (p := firstHit c N ℓ p q₂) (q := q₁) (k := firstHit c N ℓ p q₁)
      (firstHit_mono h hq) (firstHit_mem h p q₁).2
  · exact firstHit_min (p := p) (q := q₁) (k := firstHit c N ℓ (firstHit c N ℓ p q₂) q₁)
      (le_trans (firstHit_le h p q₂) (firstHit_le h _ q₁)) (firstHit_mem h _ q₁).2

private lemma firstHit_eq_of_le_label (h : IsLabelledContour c N ℓ) {p : ℕ} {q : ℤ}
    (hq : cutLabelAt c N ℓ p ≤ q) : firstHit c N ℓ p q = p :=
  le_antisymm (firstHit_min (p := p) (q := q) (k := p) le_rfl hq) (firstHit_le h p q)

private lemma firstHit_label_eq (h : IsLabelledContour c N ℓ) {p : ℕ} {q : ℤ}
    (hq : q ≤ cutLabelAt c N ℓ p) :
    cutLabelAt c N ℓ (firstHit c N ℓ p q) = q := by
  have hle := (firstHit_mem h p q).2
  rcases eq_or_lt_of_le (firstHit_le h p q) with hEq | hlt
  · rw [← hEq] at hle ⊢
    exact le_antisymm hle hq
  · have hpos : 1 ≤ firstHit c N ℓ p q := by omega
    have hprev : q < cutLabelAt c N ℓ (firstHit c N ℓ p q - 1) :=
      firstHit_min_pos h (p := p) (q := q) (k := firstHit c N ℓ p q - 1)
        (by omega) (by omega)
    have hstep := h.sub_one_le_cutLabelAt (firstHit c N ℓ p q - 1)
    have hsucc : firstHit c N ℓ p q - 1 + 1 = firstHit c N ℓ p q := by omega
    rw [hsucc] at hstep
    omega

private lemma isCutArc_firstHit (h : IsLabelledContour c N ℓ) (p : ℕ) :
    IsCutArc c N ℓ p (firstHit c N ℓ p (cutLabelAt c N ℓ p - 1)) := by
  set S := firstHit c N ℓ p (cutLabelAt c N ℓ p - 1)
  have hle := firstHit_le h p (cutLabelAt c N ℓ p - 1)
  have hne : S ≠ p := by
    intro hEq
    have hmem : cutLabelAt c N ℓ S ≤ cutLabelAt c N ℓ p - 1 := (firstHit_mem h p _).2
    rw [hEq] at hmem
    omega
  have hlt : p < S := by omega
  have hlab : cutLabelAt c N ℓ S = cutLabelAt c N ℓ p - 1 :=
    firstHit_label_eq h (by omega)
  refine ⟨hlt, hlab, ?_⟩
  intro k hpk hkS
  have := firstHit_min_pos h hpk hkS
  omega

private lemma exists_walk_firstHit (h : IsLabelledContour c N ℓ) :
    ∀ (n : ℕ) {p : ℕ} {q : ℤ}, q ≤ cutLabelAt c N ℓ p →
      (cutLabelAt c N ℓ p - q).toNat = n →
      ∃ w : (cutGraph c N ℓ).Walk (cutVertex c N p)
        (cutVertex c N (firstHit c N ℓ p q)), w.length = n := by
  intro n
  induction n with
  | zero =>
    intro p q hq hdiff
    have hpq : cutLabelAt c N ℓ p = q := by omega
    have hS : firstHit c N ℓ p q = p := firstHit_eq_of_le_label h hpq.le
    refine ⟨(SimpleGraph.Walk.nil : (cutGraph c N ℓ).Walk (cutVertex c N p)
      (cutVertex c N p)).copy rfl (congrArg (cutVertex c N) hS.symm), ?_⟩
    simp
  | succ n ih =>
    intro p q hq hdiff
    have hqlt : q < cutLabelAt c N ℓ p := by omega
    let p' := firstHit c N ℓ p (cutLabelAt c N ℓ p - 1)
    have harc : IsCutArc c N ℓ p p' := isCutArc_firstHit h p
    have hadj : (cutGraph c N ℓ).Adj (cutVertex c N p) (cutVertex c N p') :=
      ⟨p, p', harc, Or.inl ⟨rfl, rfl⟩⟩
    have hlam' : cutLabelAt c N ℓ p' = cutLabelAt c N ℓ p - 1 := harc.2.1
    have hqle : q ≤ cutLabelAt c N ℓ p' := by omega
    have hS : firstHit c N ℓ p' q = firstHit c N ℓ p q := firstHit_comp h (p := p) (by omega)
    have hdiff' : (cutLabelAt c N ℓ p' - q).toNat = n := by
      rw [hlam']
      have : cutLabelAt c N ℓ p - 1 - q = cutLabelAt c N ℓ p - q - 1 := by omega
      rw [this]
      omega
    obtain ⟨w, hw⟩ := ih (p := p') (q := q) hqle hdiff'
    let w' := w.copy rfl (congrArg (cutVertex c N) hS)
    refine ⟨SimpleGraph.Walk.cons hadj w', ?_⟩
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hw]

private lemma cutLabelAt_ge (h : IsLabelledContour c N ℓ) (p : ℕ) :
    ℓ (c 0) - (p : ℤ) ≤ cutLabelAt c N ℓ p := by
  induction p with
  | zero =>
    rw [cutLabelAt_of_le c N ℓ (Nat.zero_le N)]
    simp
  | succ p ih =>
    have hstep := h.sub_one_le_cutLabelAt p
    push_cast at ih ⊢
    omega

private lemma firstHit_eq_of_bounded (h : IsLabelledContour c N ℓ) {i j : ℕ} (hij : i ≤ j)
    {m : ℤ} (hm : ∀ k, i ≤ k → k ≤ j → m ≤ cutLabelAt c N ℓ k) :
    firstHit c N ℓ i (m - 1) = firstHit c N ℓ j (m - 1) := by
  set S := firstHit c N ℓ i (m - 1)
  have hSle : S ≤ j → False := by
    intro hSj
    have hmem : cutLabelAt c N ℓ S ≤ m - 1 := (firstHit_mem h i (m - 1)).2
    have := hm S (firstHit_le h i (m - 1)) hSj
    omega
  have hjS : j < S := not_le.mp hSle
  refine le_antisymm ?_ ?_
  · exact firstHit_min (p := i) (q := m - 1) (k := firstHit c N ℓ j (m - 1))
      (le_trans hij (firstHit_le h j (m - 1))) (firstHit_mem h j (m - 1)).2
  · exact firstHit_min (p := j) (q := m - 1) (k := S) hjS.le (firstHit_mem h i (m - 1)).2

private lemma exists_walk_cutVertex_le (h : IsLabelledContour c N ℓ) {i j : ℕ} (hij : i ≤ j)
    {m : ℤ} (hm : ∀ k, i ≤ k → k ≤ j → m ≤ cutLabelAt c N ℓ k) :
    ∃ w : (cutGraph c N ℓ).Walk (cutVertex c N i) (cutVertex c N j),
      w.length = (cutLabelAt c N ℓ i - m + 1).toNat + (cutLabelAt c N ℓ j - m + 1).toNat := by
  have hS := firstHit_eq_of_bounded h hij hm
  have hmi : m - 1 ≤ cutLabelAt c N ℓ i := by have := hm i le_rfl hij; omega
  have hmj : m - 1 ≤ cutLabelAt c N ℓ j := by have := hm j hij le_rfl; omega
  obtain ⟨wi, hwi⟩ := exists_walk_firstHit h (cutLabelAt c N ℓ i - (m - 1)).toNat
    (p := i) (q := m - 1) hmi rfl
  obtain ⟨wj, hwj⟩ := exists_walk_firstHit h (cutLabelAt c N ℓ j - (m - 1)).toNat
    (p := j) (q := m - 1) hmj rfl
  have hieq : cutLabelAt c N ℓ i - (m - 1) = cutLabelAt c N ℓ i - m + 1 := by omega
  have hjeq : cutLabelAt c N ℓ j - (m - 1) = cutLabelAt c N ℓ j - m + 1 := by omega
  rw [hieq] at hwi
  rw [hjeq] at hwj
  let wj' := wj.reverse.copy (congrArg (cutVertex c N) hS.symm) rfl
  refine ⟨wi.append wj', ?_⟩
  rw [SimpleGraph.Walk.length_append, hwi, SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.length_reverse, hwj]

private lemma exists_cutVertex_eq (h : IsLabelledContour c N ℓ) (x : V ⊕ ℕ) :
    ∃ p : ℕ, cutVertex c N p = x := by
  cases x with
  | inl v =>
    obtain ⟨p, hp, rfl⟩ := h.exists_eq v
    exact ⟨p, cutVertex_of_le c N hp⟩
  | inr r =>
    exact ⟨N + r + 1, cutVertex_add_add_one c N r⟩

private lemma reachable_cutGraph (h : IsLabelledContour c N ℓ) (x y : V ⊕ ℕ) :
    (cutGraph c N ℓ).Reachable x y := by
  obtain ⟨p, rfl⟩ := exists_cutVertex_eq h x
  obtain ⟨q, rfl⟩ := exists_cutVertex_eq h y
  rcases le_total p q with hpq | hpq
  · set m : ℤ := ℓ (c 0) - (q : ℤ)
    have hm : ∀ k, p ≤ k → k ≤ q → m ≤ cutLabelAt c N ℓ k := by
      intro k hpk hkq
      have hge : ℓ (c 0) - (k : ℤ) ≤ cutLabelAt c N ℓ k := cutLabelAt_ge h k
      have hkq' : (k : ℤ) ≤ (q : ℤ) := by exact_mod_cast hkq
      omega
    obtain ⟨w, _⟩ := exists_walk_cutVertex_le h hpq hm
    exact ⟨w⟩
  · set m : ℤ := ℓ (c 0) - (p : ℤ)
    have hm : ∀ k, q ≤ k → k ≤ p → m ≤ cutLabelAt c N ℓ k := by
      intro k hqk hkp
      have hge : ℓ (c 0) - (k : ℤ) ≤ cutLabelAt c N ℓ k := cutLabelAt_ge h k
      have hkp' : (k : ℤ) ≤ (p : ℤ) := by exact_mod_cast hkp
      omega
    obtain ⟨w, _⟩ := exists_walk_cutVertex_le h hpq hm
    exact ⟨w.reverse⟩

/-- The cut graph is connected. -/
theorem connected_cutGraph (h : IsLabelledContour c N ℓ) : (cutGraph c N ℓ).Connected where
  preconnected := fun x y => reachable_cutGraph h x y
  nonempty := ⟨.inl (c 0)⟩

private lemma abs_cutLabel_sub_eq_one_of_adj (_h : IsLabelledContour c N ℓ) {x y : V ⊕ ℕ}
    (hxy : (cutGraph c N ℓ).Adj x y) : |cutLabel c ℓ x - cutLabel c ℓ y| = 1 := by
  rcases hxy with ⟨i, j, harc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · change |cutLabelAt c N ℓ i - cutLabelAt c N ℓ j| = 1
    rw [harc.2.1]
    have : cutLabelAt c N ℓ i - (cutLabelAt c N ℓ i - 1) = 1 := by omega
    rw [this, abs_one]
  · change |cutLabelAt c N ℓ j - cutLabelAt c N ℓ i| = 1
    rw [harc.2.1]
    have : (cutLabelAt c N ℓ i - 1) - cutLabelAt c N ℓ i = -1 := by omega
    rw [this, abs_neg, abs_one]

private lemma abs_cutLabel_sub_le_length (h : IsLabelledContour c N ℓ) {x y : V ⊕ ℕ}
    (w : (cutGraph c N ℓ).Walk x y) :
    |cutLabel c ℓ x - cutLabel c ℓ y| ≤ ((w.length : ℕ) : ℤ) := by
  induction w with
  | nil => simp
  | cons hadj p ih =>
    rename_i u v z
    have h1 : |cutLabel c ℓ u - cutLabel c ℓ v| = 1 :=
      abs_cutLabel_sub_eq_one_of_adj h hadj
    have htri : |cutLabel c ℓ u - cutLabel c ℓ z| ≤
        |cutLabel c ℓ u - cutLabel c ℓ v| + |cutLabel c ℓ v - cutLabel c ℓ z| := by
      have heq : cutLabel c ℓ u - cutLabel c ℓ z =
          (cutLabel c ℓ u - cutLabel c ℓ v) + (cutLabel c ℓ v - cutLabel c ℓ z) := by omega
      rw [heq]
      exact abs_add_le _ _
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    omega

/-- The labels are `1`-Lipschitz for the distance of the cut graph. -/
theorem abs_cutLabel_sub_le_dist (h : IsLabelledContour c N ℓ) (x y : V ⊕ ℕ) :
    |cutLabel c ℓ x - cutLabel c ℓ y| ≤ (cutGraph c N ℓ).dist x y := by
  obtain ⟨w, hw⟩ := (connected_cutGraph h).exists_walk_length_eq_dist x y
  rw [← hw]
  exact abs_cutLabel_sub_le_length h w

private lemma adj_cutRight_succ (h : IsLabelledContour c N ℓ) (r : ℕ) :
    (cutGraph c N ℓ).Adj (cutRight c N r) (cutRight c N (r + 1)) := by
  have h2 : N + r + 1 = N + (r + 1) := Nat.add_assoc N r 1
  refine ⟨N + r, N + r + 1, ⟨by omega, ?_, ?_⟩, Or.inl ⟨rfl, ?_⟩⟩
  · rw [h2, h.cutLabelAt_add (r + 1), h.cutLabelAt_add r]
    push_cast
    omega
  · intro k hk1 hk2
    have hk : k = N + r := by omega
    rw [hk]
  · rfl

private lemma exists_walk_cutRight (h : IsLabelledContour c N ℓ) (r k : ℕ) :
    ∃ w : (cutGraph c N ℓ).Walk (cutRight c N r) (cutRight c N (r + k)), w.length = k := by
  induction k with
  | zero =>
    exact ⟨(SimpleGraph.Walk.nil).copy rfl (by rw [Nat.add_zero]), by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    have hadj' : (cutGraph c N ℓ).Adj (cutRight c N (r + k)) (cutRight c N (r + (k + 1))) := by
      rw [← Nat.add_assoc]
      exact adj_cutRight_succ h (r + k)
    exact ⟨w.append hadj'.toWalk, by
      rw [SimpleGraph.Walk.length_append, hw, SimpleGraph.Adj.length_toWalk]⟩

/-- **Distances along the right boundary** are the differences of the labels. -/
theorem dist_cutRight (h : IsLabelledContour c N ℓ) (r r' : ℕ) :
    ((cutGraph c N ℓ).dist (cutRight c N r) (cutRight c N r') : ℤ) = |(r : ℤ) - r'| := by
  have hlabel (s : ℕ) : cutLabel c ℓ (cutRight c N s) = ℓ (c 0) - s := by
    simpa [cutRight, cutLabelAt] using h.cutLabelAt_add s
  have lower (a b : ℕ) :
      |(a : ℤ) - b| ≤ ((cutGraph c N ℓ).dist (cutRight c N a) (cutRight c N b) : ℤ) := by
    have h1 := abs_cutLabel_sub_le_dist h (cutRight c N a) (cutRight c N b)
    rw [hlabel a, hlabel b] at h1
    have heq : |(ℓ (c 0) - (a : ℤ)) - (ℓ (c 0) - (b : ℤ))| = |(a : ℤ) - b| := by
      have hsub : (ℓ (c 0) - (a : ℤ)) - (ℓ (c 0) - (b : ℤ)) = -((a : ℤ) - b) := by omega
      rw [hsub, abs_neg]
    rwa [heq] at h1
  have upper (a b : ℕ) (hab : a ≤ b) :
      ((cutGraph c N ℓ).dist (cutRight c N a) (cutRight c N b) : ℤ) ≤ |(a : ℤ) - b| := by
    obtain ⟨w, hw⟩ := exists_walk_cutRight h a (b - a)
    have hdist : (cutGraph c N ℓ).dist (cutRight c N a) (cutRight c N b) ≤ b - a := by
      have h1 : (cutGraph c N ℓ).dist (cutRight c N a) (cutRight c N (a + (b - a))) ≤ w.length :=
        SimpleGraph.dist_le w
      rw [hw] at h1
      have hsum : a + (b - a) = b := Nat.add_sub_of_le hab
      simpa [hsum] using h1
    have hcast : ((b - a : ℕ) : ℤ) = |(a : ℤ) - b| := by
      rw [Nat.cast_sub hab]
      have hle : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
      rw [abs_of_nonpos (by omega)]
      omega
    have hdist_int : ((cutGraph c N ℓ).dist (cutRight c N a) (cutRight c N b) : ℤ) ≤
        ((b - a : ℕ) : ℤ) := by exact_mod_cast hdist
    rwa [← hcast]
  rcases le_total r r' with hle | hle
  · exact le_antisymm (upper r r' hle) (lower r r')
  · have hcomm : ((cutGraph c N ℓ).dist (cutRight c N r) (cutRight c N r') : ℤ) =
        ((cutGraph c N ℓ).dist (cutRight c N r') (cutRight c N r) : ℤ) := by
      rw [SimpleGraph.dist_comm]
    rw [hcomm]
    refine le_antisymm ?_ ?_
    · have hu := upper r' r hle
      rwa [abs_sub_comm] at hu
    · have hl := lower r r'
      rwa [hcomm] at hl

private noncomputable def leftPos (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (r : ℕ) : ℕ :=
  sInf {p : ℕ | cutLabelAt c N ℓ p = ℓ (c 0) - r}

private lemma leftPos_nonempty (h : IsLabelledContour c N ℓ) (r : ℕ) :
    ({p : ℕ | cutLabelAt c N ℓ p = ℓ (c 0) - r}).Nonempty :=
  ⟨N + r, h.cutLabelAt_add r⟩

private lemma leftPos_mem (h : IsLabelledContour c N ℓ) (r : ℕ) :
    cutLabelAt c N ℓ (leftPos c N ℓ r) = ℓ (c 0) - r :=
  Nat.sInf_mem (leftPos_nonempty h r)

private lemma leftPos_zero (_h : IsLabelledContour c N ℓ) : leftPos c N ℓ 0 = 0 := by
  have h0 : cutLabelAt c N ℓ 0 = ℓ (c 0) - 0 := by
    rw [cutLabelAt_of_le c N ℓ (Nat.zero_le N)]
    simp
  have hle : leftPos c N ℓ 0 ≤ 0 := Nat.sInf_le h0
  omega

private lemma leftPos_le_add (h : IsLabelledContour c N ℓ) (r : ℕ) :
    leftPos c N ℓ r ≤ N + r := Nat.sInf_le (h.cutLabelAt_add r)

private lemma leftPos_eq_firstHit (h : IsLabelledContour c N ℓ) (r : ℕ) :
    leftPos c N ℓ r = firstHit c N ℓ 0 (ℓ (c 0) - r) := by
  set S := firstHit c N ℓ 0 (ℓ (c 0) - r)
  have hq : ℓ (c 0) - (r : ℤ) ≤ cutLabelAt c N ℓ 0 := by
    rw [cutLabelAt_of_le c N ℓ (Nat.zero_le N)]
    omega
  have hS : cutLabelAt c N ℓ S = ℓ (c 0) - r := firstHit_label_eq h hq
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le hS
  · exact firstHit_min (p := 0) (q := ℓ (c 0) - r) (k := leftPos c N ℓ r) (Nat.zero_le _)
      (le_of_eq (leftPos_mem h r))

private lemma leftPos_isCutArc (h : IsLabelledContour c N ℓ) (r : ℕ) :
    IsCutArc c N ℓ (leftPos c N ℓ r) (leftPos c N ℓ (r + 1)) := by
  have hq : ℓ (c 0) - ((r + 1 : ℕ) : ℤ) ≤ ℓ (c 0) - (r : ℤ) := by push_cast; omega
  have hcomp := firstHit_comp (h := h) (p := 0) (q₁ := ℓ (c 0) - ((r + 1 : ℕ) : ℤ))
    (q₂ := ℓ (c 0) - (r : ℤ)) hq
  have hlab : cutLabelAt c N ℓ (firstHit c N ℓ 0 (ℓ (c 0) - (r : ℤ))) =
      ℓ (c 0) - (r : ℤ) := by
    refine firstHit_label_eq h ?_
    rw [cutLabelAt_of_le c N ℓ (Nat.zero_le N)]
    omega
  have hqeq : ℓ (c 0) - (r : ℤ) - 1 = ℓ (c 0) - ((r + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [leftPos_eq_firstHit h (r + 1), leftPos_eq_firstHit h r]
  have harc := isCutArc_firstHit h (firstHit c N ℓ 0 (ℓ (c 0) - (r : ℤ)))
  rw [hlab, hqeq, hcomp] at harc
  exact harc

private lemma adj_cutLeft_succ (h : IsLabelledContour c N ℓ) (r : ℕ) :
    (cutGraph c N ℓ).Adj (cutLeft c N ℓ r) (cutLeft c N ℓ (r + 1)) := by
  refine ⟨leftPos c N ℓ r, leftPos c N ℓ (r + 1), leftPos_isCutArc h r, Or.inl ⟨?_, ?_⟩⟩
  · rfl
  · rfl

/-- The labels on the left boundary. -/
theorem cutLabel_cutLeft (h : IsLabelledContour c N ℓ) (r : ℕ) :
    cutLabel c ℓ (cutLeft c N ℓ r) = ℓ (c 0) - r := by
  change cutLabelAt c N ℓ (leftPos c N ℓ r) = ℓ (c 0) - r
  exact leftPos_mem h r

private lemma exists_walk_cutLeft (h : IsLabelledContour c N ℓ) (r k : ℕ) :
    ∃ w : (cutGraph c N ℓ).Walk (cutLeft c N ℓ r) (cutLeft c N ℓ (r + k)), w.length = k := by
  induction k with
  | zero =>
    exact ⟨(SimpleGraph.Walk.nil).copy rfl (by rw [Nat.add_zero]), by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    have hadj' : (cutGraph c N ℓ).Adj (cutLeft c N ℓ (r + k))
        (cutLeft c N ℓ (r + (k + 1))) := by
      rw [← Nat.add_assoc]
      exact adj_cutLeft_succ h (r + k)
    exact ⟨w.append hadj'.toWalk, by
      rw [SimpleGraph.Walk.length_append, hw, SimpleGraph.Adj.length_toWalk]⟩

/-- **Distances along the left boundary** are the differences of the labels. -/
theorem dist_cutLeft (h : IsLabelledContour c N ℓ) (r r' : ℕ) :
    ((cutGraph c N ℓ).dist (cutLeft c N ℓ r) (cutLeft c N ℓ r') : ℤ) = |(r : ℤ) - r'| := by
  have hlabel (s : ℕ) : cutLabel c ℓ (cutLeft c N ℓ s) = ℓ (c 0) - s := cutLabel_cutLeft h s
  have lower (a b : ℕ) :
      |(a : ℤ) - b| ≤ ((cutGraph c N ℓ).dist (cutLeft c N ℓ a) (cutLeft c N ℓ b) : ℤ) := by
    have h1 := abs_cutLabel_sub_le_dist h (cutLeft c N ℓ a) (cutLeft c N ℓ b)
    rw [hlabel a, hlabel b] at h1
    have heq : |(ℓ (c 0) - (a : ℤ)) - (ℓ (c 0) - (b : ℤ))| = |(a : ℤ) - b| := by
      have hsub : (ℓ (c 0) - (a : ℤ)) - (ℓ (c 0) - (b : ℤ)) = -((a : ℤ) - b) := by omega
      rw [hsub, abs_neg]
    rwa [heq] at h1
  have upper (a b : ℕ) (hab : a ≤ b) :
      ((cutGraph c N ℓ).dist (cutLeft c N ℓ a) (cutLeft c N ℓ b) : ℤ) ≤ |(a : ℤ) - b| := by
    obtain ⟨w, hw⟩ := exists_walk_cutLeft h a (b - a)
    have hdist : (cutGraph c N ℓ).dist (cutLeft c N ℓ a) (cutLeft c N ℓ b) ≤ b - a := by
      have h1 : (cutGraph c N ℓ).dist (cutLeft c N ℓ a) (cutLeft c N ℓ (a + (b - a))) ≤
          w.length := SimpleGraph.dist_le w
      rw [hw] at h1
      have hsum : a + (b - a) = b := Nat.add_sub_of_le hab
      simpa [hsum] using h1
    have hcast : ((b - a : ℕ) : ℤ) = |(a : ℤ) - b| := by
      rw [Nat.cast_sub hab]
      have hle : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
      rw [abs_of_nonpos (by omega)]
      omega
    have hdist_int : ((cutGraph c N ℓ).dist (cutLeft c N ℓ a) (cutLeft c N ℓ b) : ℤ) ≤
        ((b - a : ℕ) : ℤ) := by exact_mod_cast hdist
    rwa [← hcast]
  rcases le_total r r' with hle | hle
  · exact le_antisymm (upper r r' hle) (lower r r')
  · have hcomm : ((cutGraph c N ℓ).dist (cutLeft c N ℓ r) (cutLeft c N ℓ r') : ℤ) =
        ((cutGraph c N ℓ).dist (cutLeft c N ℓ r') (cutLeft c N ℓ r) : ℤ) := by
      rw [SimpleGraph.dist_comm]
    rw [hcomm]
    refine le_antisymm ?_ ?_
    · have hu := upper r' r hle
      rwa [abs_sub_comm] at hu
    · have hl := lower r r'
      rwa [hcomm] at hl

/-- The two boundaries meet at the levels that are less than all labels of the contour. -/
theorem cutLeft_eq_cutRight (h : IsLabelledContour c N ℓ) {r : ℕ}
    (hr : ∀ v, ℓ (c 0) - r < ℓ v) : cutLeft c N ℓ r = cutRight c N r := by
  have hpos : leftPos c N ℓ r = N + r := by
    have hmem : N + r ∈ {p : ℕ | cutLabelAt c N ℓ p = ℓ (c 0) - r} := h.cutLabelAt_add r
    have hle : leftPos c N ℓ r ≤ N + r := Nat.sInf_le hmem
    have hmem' : cutLabelAt c N ℓ (leftPos c N ℓ r) = ℓ (c 0) - r := leftPos_mem h r
    have hnotlt : ¬ leftPos c N ℓ r < N + r := by
      intro hlt
      rcases lt_or_ge (leftPos c N ℓ r) N with hltN | hgeN
      · have hp : leftPos c N ℓ r ≤ N := hltN.le
        rw [cutLabelAt_of_le c N ℓ hp] at hmem'
        have := hr (c (leftPos c N ℓ r))
        omega
      · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hgeN
        have hslt : s < r := by omega
        rw [hs, h.cutLabelAt_add s] at hmem'
        omega
    omega
  change cutVertex c N (leftPos c N ℓ r) = cutVertex c N (N + r)
  rw [hpos]

/-- **Upper bound for the distances of the cut graph.** If the labels are at least `m`
between two positions of the cut contour, then the distance of their vertices is at most the
sum of their labels minus `2 m`, plus `2`. -/
theorem dist_cutVertex_le (h : IsLabelledContour c N ℓ) {i j : ℕ} (hij : i ≤ j) {m : ℤ}
    (hm : ∀ k, i ≤ k → k ≤ j → m ≤ cutLabelAt c N ℓ k) :
    ((cutGraph c N ℓ).dist (cutVertex c N i) (cutVertex c N j) : ℤ) ≤
      cutLabelAt c N ℓ i + cutLabelAt c N ℓ j - 2 * m + 2 := by
  obtain ⟨w, hw⟩ := exists_walk_cutVertex_le h hij hm
  have hdist : (cutGraph c N ℓ).dist (cutVertex c N i) (cutVertex c N j) ≤ w.length :=
    SimpleGraph.dist_le w
  have hmi : 0 ≤ cutLabelAt c N ℓ i - m + 1 := by have := hm i le_rfl hij; omega
  have hmj : 0 ≤ cutLabelAt c N ℓ j - m + 1 := by have := hm j hij le_rfl; omega
  have hcast : ((w.length : ℕ) : ℤ) = cutLabelAt c N ℓ i + cutLabelAt c N ℓ j - 2 * m + 2 := by
    rw [hw]
    have h1 : (((cutLabelAt c N ℓ i - m + 1).toNat : ℕ) : ℤ) = cutLabelAt c N ℓ i - m + 1 :=
      Int.toNat_of_nonneg hmi
    have h2 : (((cutLabelAt c N ℓ j - m + 1).toNat : ℕ) : ℤ) = cutLabelAt c N ℓ j - m + 1 :=
      Int.toNat_of_nonneg hmj
    push_cast
    rw [h1, h2]
    omega
  have hdist_int : ((cutGraph c N ℓ).dist (cutVertex c N i) (cutVertex c N j) : ℤ) ≤
      ((w.length : ℕ) : ℤ) := by exact_mod_cast hdist
  rwa [hcast] at hdist_int

/-- **Distances to the point where the boundaries meet** are the labels, shifted so that
the least one is `1`. -/
theorem dist_cutRight_of_isLeast (h : IsLabelledContour c N ℓ) {w : V}
    (hw : ∀ v, ℓ w ≤ ℓ v) {r : ℕ} (hr : ℓ (c 0) - r = ℓ w - 1) (v : V) :
    ((cutGraph c N ℓ).dist (.inl v) (cutRight c N r) : ℤ) = ℓ v - ℓ w + 1 := by
  have hlabel (s : ℕ) : cutLabel c ℓ (cutRight c N s) = ℓ (c 0) - s := by
    simpa [cutRight, cutLabelAt] using h.cutLabelAt_add s
  have lower : ℓ v - ℓ w + 1 ≤
      ((cutGraph c N ℓ).dist (.inl v) (cutRight c N r) : ℤ) := by
    have h1 := abs_cutLabel_sub_le_dist h (.inl v) (cutRight c N r)
    rw [cutLabel_inl, hlabel r] at h1
    have hnonneg : 0 ≤ ℓ v - (ℓ (c 0) - (r : ℤ)) := by
      rw [hr]
      have := hw v
      omega
    rw [abs_of_nonneg hnonneg] at h1
    rw [hr] at h1
    have heq : ℓ v - (ℓ w - 1) = ℓ v - ℓ w + 1 := by omega
    rwa [heq] at h1
  have upper : ((cutGraph c N ℓ).dist (.inl v) (cutRight c N r) : ℤ) ≤ ℓ v - ℓ w + 1 := by
    obtain ⟨p, hpN, rfl⟩ := h.exists_eq v
    set q : ℤ := ℓ (c 0) - (r : ℤ)
    have hq : q = ℓ w - 1 := hr
    have hqle : q ≤ cutLabelAt c N ℓ p := by
      rw [cutLabelAt_of_le c N ℓ hpN, hq]
      have := hw (c p)
      omega
    obtain ⟨wk, hwk⟩ := exists_walk_firstHit h (cutLabelAt c N ℓ p - q).toNat
      (p := p) (q := q) hqle rfl
    have hS : firstHit c N ℓ p q = N + r := by
      have hNmem : cutLabelAt c N ℓ (N + r) ≤ q := by
        rw [h.cutLabelAt_add r]
      have hle : firstHit c N ℓ p q ≤ N + r :=
        firstHit_min (p := p) (q := q) (k := N + r) (by omega) hNmem
      have hge : N + r ≤ firstHit c N ℓ p q := by
        by_contra hlt
        have hlt' : firstHit c N ℓ p q < N + r := by omega
        have hpk : p ≤ firstHit c N ℓ p q := firstHit_le h p q
        have hmem := (firstHit_mem h p q).2
        have hgt : q < cutLabelAt c N ℓ (firstHit c N ℓ p q) := by
          rcases le_or_gt (firstHit c N ℓ p q) N with hleN | hgtN
          · rw [cutLabelAt_of_le c N ℓ hleN]
            have := hw (c (firstHit c N ℓ p q))
            omega
          · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hgtN)
            have hslt : s < r := by omega
            rw [hs, h.cutLabelAt_add s]
            omega
        omega
      omega
    have hdist : (cutGraph c N ℓ).dist (.inl (c p)) (cutRight c N r) ≤ wk.length := by
      let wk'' := wk.copy (cutVertex_of_le c N hpN) (congrArg (cutVertex c N) hS)
      have h1 : (cutGraph c N ℓ).dist (.inl (c p)) (cutRight c N r) ≤ wk''.length :=
        SimpleGraph.dist_le wk''
      rwa [SimpleGraph.Walk.length_copy] at h1
    have hcast : ((wk.length : ℕ) : ℤ) = ℓ (c p) - ℓ w + 1 := by
      rw [hwk]
      have hnonneg : 0 ≤ cutLabelAt c N ℓ p - q := by
        rw [cutLabelAt_of_le c N ℓ hpN, hq]
        have := hw (c p)
        omega
      rw [Int.toNat_of_nonneg hnonneg, cutLabelAt_of_le c N ℓ hpN, hq]
      omega
    have hdist_int : ((cutGraph c N ℓ).dist (.inl (c p)) (cutRight c N r) : ℤ) ≤
        ((wk.length : ℕ) : ℤ) := by exact_mod_cast hdist
    rwa [hcast] at hdist_int
  exact le_antisymm upper lower

/-- The right boundary is at distance one of the last visits: if the labels are at least
`ℓ (c 0) - r` from the position `j` on, and equal to it at `j`, then the vertex of `j` is
adjacent to the vertex number `r + 1` of the right boundary. -/
theorem adj_cutRight (h : IsLabelledContour c N ℓ) {j r : ℕ} (hj : j ≤ N)
    (hjr : ℓ (c j) = ℓ (c 0) - r)
    (hm : ∀ k, j ≤ k → k ≤ N → ℓ (c j) ≤ ℓ (c k)) :
    (cutGraph c N ℓ).Adj (.inl (c j)) (cutRight c N (r + 1)) := by
  have hlamj : cutLabelAt c N ℓ j = ℓ (c 0) - r := by
    rw [cutLabelAt_of_le c N ℓ hj, hjr]
  have hlamS : cutLabelAt c N ℓ (N + r + 1) = ℓ (c 0) - r - 1 := by
    rw [cutLabelAt, cutVertex_add_add_one, cutLabel_inr]
  have harc : IsCutArc c N ℓ j (N + r + 1) := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [hlamS, hlamj]
    · intro k hjk hkNr
      rcases le_or_gt k N with hkN | hkgtN
      · rw [cutLabelAt_of_le c N ℓ hkN, cutLabelAt_of_le c N ℓ hj]
        exact hm k hjk hkN
      · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hkgtN)
        have hsle : s ≤ r := by omega
        rw [hs, h.cutLabelAt_add s, hlamj]
        omega
  refine ⟨j, N + r + 1, harc, Or.inl ⟨?_, ?_⟩⟩
  · exact cutVertex_of_le c N hj
  · rw [cutVertex_add_add_one]
    exact (cutRight_add_one c N r).symm

private lemma leftPos_gt_N_eq (h : IsLabelledContour c N ℓ) {s : ℕ}
    (hgt : N < leftPos c N ℓ s) : leftPos c N ℓ s = N + s := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hgt)
  have h1 : cutLabelAt c N ℓ (leftPos c N ℓ s) = ℓ (c 0) - (s : ℤ) := leftPos_mem h s
  rw [ht, h.cutLabelAt_add t] at h1
  have ht_eq : t = s := by
    have : (ℓ (c 0) - (t : ℤ)) = (ℓ (c 0) - (s : ℤ)) := h1
    omega
  omega

private lemma cutProj_cutLeft (h : IsLabelledContour c N ℓ) (s : ℕ) :
    cutProj c N ℓ (cutLeft c N ℓ s) = (cutLeft c N ℓ s).getLeft? := by
  by_cases hle : leftPos c N ℓ s ≤ N
  · have hcut : cutLeft c N ℓ s = .inl (c (leftPos c N ℓ s)) := by
      change cutVertex c N (leftPos c N ℓ s) = _
      exact cutVertex_of_le c N hle
    rw [hcut]
    rfl
  · have hgt : N < leftPos c N ℓ s := Nat.lt_of_not_ge hle
    have hp : leftPos c N ℓ s = N + s := leftPos_gt_N_eq h hgt
    have hs1 : 1 ≤ s := by
      have := leftPos_le_add h s
      omega
    obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    have hcut : cutLeft c N ℓ s = .inr s' := by
      change cutVertex c N (leftPos c N ℓ s) = _
      have hNs : N + s = N + s' + 1 := by omega
      rw [hp, hNs]
      exact cutVertex_add_add_one c N s'
    rw [hcut]
    change (cutLeft c N ℓ (s' + 1)).getLeft? = (Sum.inr s' : V ⊕ ℕ).getLeft?
    have hsum : s' + 1 = s := by omega
    rw [hsum, hcut]

private lemma cutProj_cutVertex_of_gt (_h : IsLabelledContour c N ℓ) {j : ℕ} (hj : N < j) :
    cutProj c N ℓ (cutVertex c N j) = (cutLeft c N ℓ (j - N)).getLeft? := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj.le
  have hr : 1 ≤ r := by omega
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have hcut : cutVertex c N (N + r) = .inr r' := by
    have hNr : N + r = N + r' + 1 := by omega
    rw [hNr]
    exact cutVertex_add_add_one c N r'
  rw [hcut]
  change (cutLeft c N ℓ (r' + 1)).getLeft? = (cutLeft c N ℓ (N + r - N)).getLeft?
  have h1 : r' + 1 = r := by omega
  have h2 : N + r - N = r := by omega
  rw [h1, h2]

private lemma cutProj_cutVertex_add_eq_leftPos (h : IsLabelledContour c N ℓ) (s : ℕ) :
    cutProj c N ℓ (cutVertex c N (N + s)) =
      cutProj c N ℓ (cutVertex c N (leftPos c N ℓ s)) := by
  rcases s with _ | s
  · rw [leftPos_zero h, Nat.add_zero]
    rw [cutVertex_of_le c N le_rfl, cutVertex_of_le c N (Nat.zero_le N)]
    simp [cutProj, h.last]
  · have hs : N + (s + 1) = N + s + 1 := by omega
    rw [hs, cutVertex_add_add_one]
    change (cutLeft c N ℓ (s + 1)).getLeft? =
      cutProj c N ℓ (cutLeft c N ℓ (s + 1))
    rw [cutProj_cutLeft h (s + 1)]

private lemma cyclicTarget_unique {i : ℕ} {b b' : Option V}
    (hb : IsCyclicTarget c N ℓ i b) (hb' : IsCyclicTarget c N ℓ i b') : b = b' := by
  cases b with
  | none =>
    cases b' with
    | none => rfl
    | some v' =>
      exfalso
      obtain ⟨m', _, _, hlab', _⟩ := hb'
      have := hb v'
      rw [hlab'] at this
      omega
  | some v =>
    cases b' with
    | none =>
      exfalso
      obtain ⟨m, _, _, hlab, _⟩ := hb
      have := hb' v
      rw [hlab] at this
      omega
    | some v' =>
      obtain ⟨m, _, hcm, hlab, hmin⟩ := hb
      obtain ⟨m', _, hcm', hlab', hmin'⟩ := hb'
      have hmeq : m = m' := by
        rcases lt_trichotomy m m' with hlt | heq | hgt
        · have := hmin' m hlt
          rw [hcm] at this
          omega
        · exact heq
        · have := hmin m' hgt
          rw [hcm'] at this
          omega
      subst hmeq
      rw [← hcm, ← hcm']

private lemma cyclicTarget_eq_cutProj_firstHit (h : IsLabelledContour c N ℓ) {i : ℕ}
    (hi : i < N) :
    IsCyclicTarget c N ℓ i
      (cutProj c N ℓ (cutVertex c N (firstHit c N ℓ i (cutLabelAt c N ℓ i - 1)))) := by
  set q : ℤ := cutLabelAt c N ℓ i - 1
  set j : ℕ := firstHit c N ℓ i q
  have hqdef : q = cutLabelAt c N ℓ i - 1 := rfl
  have hjdef : j = firstHit c N ℓ i q := rfl
  have harc : IsCutArc c N ℓ i j := isCutArc_firstHit h i
  have hij : i < j := harc.1
  have hlamj : cutLabelAt c N ℓ j = q := harc.2.1
  have hbound : ∀ k, i ≤ k → k < j → cutLabelAt c N ℓ i ≤ cutLabelAt c N ℓ k := harc.2.2
  have hlami : cutLabelAt c N ℓ i = ℓ (c i) := cutLabelAt_of_le c N ℓ hi.le
  change IsCyclicTarget c N ℓ i (cutProj c N ℓ (cutVertex c N j))
  by_cases hjN : j ≤ N
  · rw [cutVertex_of_le c N hjN]
    change IsCyclicTarget c N ℓ i (some (c j))
    refine ⟨j - i, ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · have hsum : i + (j - i) = j := Nat.add_sub_of_le harc.1.le
      rw [hsum]
      rcases eq_or_lt_of_le hjN with hEq | hlt
      · rw [hEq, Nat.mod_self]
        exact h.last.symm
      · rw [Nat.mod_eq_of_lt hlt]
    · rw [cutLabelAt_of_le c N ℓ hjN] at hlamj
      rw [← hlami, hlamj]
    · intro k hk
      have hkN : i + k < N := by omega
      rw [Nat.mod_eq_of_lt hkN, ← cutLabelAt_of_le c N ℓ (p := i + k) hkN.le, ← hlami]
      exact hbound (i + k) (by omega) (by omega)
  · have hgt : N < j := Nat.lt_of_not_ge hjN
    rw [cutProj_cutVertex_of_gt h hgt]
    set s : ℕ := j - N
    have hs : j = N + s := by omega
    have hs1 : 1 ≤ s := by omega
    have hlam_s : ℓ (c 0) - (s : ℤ) = q := by
      rw [← hlamj, hs, h.cutLabelAt_add s]
    have hphi : leftPos c N ℓ s = firstHit c N ℓ 0 q := by
      rw [leftPos_eq_firstHit h s, hlam_s]
    set φ : ℕ := leftPos c N ℓ s
    have hlamφ : cutLabelAt c N ℓ φ = q := by
      have := leftPos_mem h s
      rw [hlam_s] at this
      exact this
    by_cases hφN : φ ≤ N
    · have hget : (cutLeft c N ℓ s).getLeft? = some (c φ) := by
        have hcut : cutLeft c N ℓ s = .inl (c φ) := by
          change cutVertex c N φ = _
          exact cutVertex_of_le c N hφN
        rw [hcut]
        rfl
      rw [hget]
      have hφi : φ < i := by
        by_contra hge
        have hmem := hbound φ (by omega) (by omega)
        rw [hlamφ] at hmem
        omega
      refine ⟨N - i + φ, ?_, ?_, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        omega
      · have hsum : i + (N - i + φ) = N + φ := by omega
        rw [hsum]
        have hmod : (N + φ) % N = φ := by
          rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
      · rw [← cutLabelAt_of_le c N ℓ (p := φ) hφN,
          ← cutLabelAt_of_le c N ℓ (p := i) hi.le, hlamφ]
      · intro k hk
        rcases lt_or_ge k (N - i) with hkN | hkNi
        · have hsumN : i + k < N := by omega
          rw [Nat.mod_eq_of_lt hsumN, ← cutLabelAt_of_le c N ℓ (p := i + k) hsumN.le, ← hlami]
          exact hbound (i + k) (by omega) (by omega)
        · set t : ℕ := k - (N - i)
          have htφ : t < φ := by omega
          have htN : t < N := by omega
          have hsum : i + k = N + t := by omega
          have hmod : (i + k) % N = t := by
            rw [hsum, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt htN]
          rw [hmod, ← cutLabelAt_of_le c N ℓ (p := t) htN.le, ← hlami]
          have hqgt : q < cutLabelAt c N ℓ t := by
            have hltφ : t < firstHit c N ℓ 0 q := by omega
            exact firstHit_min_pos h (p := 0) (q := q) (k := t) (Nat.zero_le t) hltφ
          omega
    · have hφgt : N < φ := Nat.lt_of_not_ge hφN
      have hφeq : φ = N + s := leftPos_gt_N_eq h hφgt
      have hφj : φ = j := by
        rw [hφeq, hs]
      have hcut_eq : cutLeft c N ℓ s = cutVertex c N j := by
        change cutVertex c N φ = cutVertex c N j
        rw [hφj]
      have hj_inr : cutVertex c N j = .inr (j - N - 1) := by
        have hjN : j = N + (j - N - 1) + 1 := by omega
        conv_lhs => rw [hjN]
        exact cutVertex_add_add_one c N (j - N - 1)
      have hget : (cutLeft c N ℓ s).getLeft? = none := by
        rw [hcut_eq, hj_inr]
        rfl
      rw [hget]
      intro v
      obtain ⟨p, hpN, rfl⟩ := h.exists_eq v
      have hpφ : p < φ := by
        rw [hφeq]
        omega
      have hpfirst : p < firstHit c N ℓ 0 q := by
        rwa [← hphi]
      have hqgt : q < cutLabelAt c N ℓ p :=
        firstHit_min_pos h (p := 0) (q := q) (k := p) (Nat.zero_le p) hpfirst
      rw [cutLabelAt_of_le c N ℓ hpN] at hqgt
      rw [← hlami]
      omega

private lemma eq_cutProj_firstHit_of_cyclicTarget (h : IsLabelledContour c N ℓ) {i : ℕ}
    (hi : i < N) {b : Option V} (hb : IsCyclicTarget c N ℓ i b) :
    b = cutProj c N ℓ (cutVertex c N (firstHit c N ℓ i (cutLabelAt c N ℓ i - 1))) :=
  cyclicTarget_unique hb (cyclicTarget_eq_cutProj_firstHit h hi)

private lemma eq_firstHit_of_isCutArc (h : IsLabelledContour c N ℓ) {i j : ℕ}
    (harc : IsCutArc c N ℓ i j) :
    j = firstHit c N ℓ i (cutLabelAt c N ℓ i - 1) := by
  have hij : i < j := harc.1
  refine le_antisymm ?_ ?_
  · by_contra hlt
    have hlt' : firstHit c N ℓ i (cutLabelAt c N ℓ i - 1) < j := not_le.mp hlt
    have hpk := firstHit_le h i (cutLabelAt c N ℓ i - 1)
    have hmem := (firstHit_mem h i (cutLabelAt c N ℓ i - 1)).2
    have hbound := harc.2.2 (firstHit c N ℓ i (cutLabelAt c N ℓ i - 1)) hpk hlt'
    omega
  · exact firstHit_min (p := i) (q := cutLabelAt c N ℓ i - 1) (k := j)
      harc.1.le (le_of_eq harc.2.1)

private lemma cutArc_of_gt (h : IsLabelledContour c N ℓ) {i j : ℕ} (harc : IsCutArc c N ℓ i j)
    (hi : N < i) : ∃ r : ℕ, i = N + r + 1 ∧ j = N + r + 2 := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
  have hs1 : 1 ≤ s := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  have hij : i < j := harc.1
  have hlami : cutLabelAt c N ℓ i = ℓ (c 0) - ((r + 1 : ℕ) : ℤ) := by
    rw [hs, h.cutLabelAt_add (r + 1)]
  have hlamj : cutLabelAt c N ℓ j = cutLabelAt c N ℓ i - 1 := harc.2.1
  have hjgt : N < j := lt_trans hi hij
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hjgt)
  have hu1 : 1 ≤ u := by omega
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
  have hlamj2 : cutLabelAt c N ℓ j = ℓ (c 0) - ((r' + 1 : ℕ) : ℤ) := by
    rw [hu, h.cutLabelAt_add (r' + 1)]
  rw [hlamj2, hlami] at hlamj
  have hr' : r' = r + 1 := by push_cast at hlamj; omega
  refine ⟨r, ?_, ?_⟩
  · omega
  · omega

private lemma adj_cutProj_arc_of_le (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    {G : SimpleGraph (Option V)} (hG : IsCyclicCornerGraph c N ℓ G)
    {i j : ℕ} (harc : IsCutArc c N ℓ i j) (hi : i ≤ N) :
    G.Adj (cutProj c N ℓ (cutVertex c N i)) (cutProj c N ℓ (cutVertex c N j)) := by
  by_cases hiN : i < N
  · -- use corner i
    have hxi : cutProj c N ℓ (cutVertex c N i) = some (c i) := by
      rw [cutVertex_of_le c N hiN.le]
      rfl
    have hjfirst : j = firstHit c N ℓ i (cutLabelAt c N ℓ i - 1) :=
      eq_firstHit_of_isCutArc h harc
    have htarget := cyclicTarget_eq_cutProj_firstHit h hiN
    rw [← hjfirst] at htarget
    rw [hxi]
    exact (hG (some (c i)) (cutProj c N ℓ (cutVertex c N j))).2
      ⟨i, hiN, Or.inl ⟨rfl, htarget⟩⟩
  · -- i = N, j > N, hence j = N + 1
    have hiEq : i = N := by omega
    have hjgt : N < j := by
      have := harc.1
      omega
    have hxi : cutProj c N ℓ (cutVertex c N i) = some (c 0) := by
      rw [hiEq, cutVertex_of_le c N le_rfl]
      change some (c N) = some (c 0)
      rw [h.last]
    have hj_eq : j = N + 1 := by
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hjgt)
      have hs1 : 1 ≤ s := by omega
      have hlamN : cutLabelAt c N ℓ N = ℓ (c 0) := by
        rw [cutLabelAt_of_le c N ℓ le_rfl, h.last]
      have hlamj : cutLabelAt c N ℓ j = cutLabelAt c N ℓ N - 1 := by
        have := harc.2.1
        rwa [hiEq] at this
      rw [hs, h.cutLabelAt_add s, hlamN] at hlamj
      have hs_eq : s = 1 := by omega
      omega
    have hxj : cutProj c N ℓ (cutVertex c N j) =
        cutProj c N ℓ (cutVertex c N (leftPos c N ℓ 1)) := by
      rw [hj_eq, cutProj_cutVertex_add_eq_leftPos h 1]
    have htarget0 : IsCyclicTarget c N ℓ 0
        (cutProj c N ℓ (cutVertex c N (leftPos c N ℓ 1))) := by
      have h0 := cyclicTarget_eq_cutProj_firstHit h hN
      have h0first : leftPos c N ℓ 1 = firstHit c N ℓ 0 (cutLabelAt c N ℓ 0 - 1) := by
        rw [leftPos_eq_firstHit h 1, cutLabelAt_of_le c N ℓ (Nat.zero_le N)]
        congr 1
      rw [← h0first] at h0
      exact h0
    rw [hxi, hxj]
    exact (hG (some (c 0)) (cutProj c N ℓ (cutVertex c N (leftPos c N ℓ 1)))).2
      ⟨0, hN, Or.inl ⟨rfl, htarget0⟩⟩

private lemma adj_cutProj_arc (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    {G : SimpleGraph (Option V)} (hG : IsCyclicCornerGraph c N ℓ G)
    {i j : ℕ} (harc : IsCutArc c N ℓ i j) :
    G.Adj (cutProj c N ℓ (cutVertex c N i)) (cutProj c N ℓ (cutVertex c N j)) ∨
      (cutProj c N ℓ (cutVertex c N i) = none ∧
        cutProj c N ℓ (cutVertex c N j) = none) := by
  by_cases hi : i ≤ N
  · exact Or.inl (adj_cutProj_arc_of_le h hN hG harc hi)
  · have higt : N < i := Nat.lt_of_not_ge hi
    obtain ⟨r, rfl, hj⟩ := cutArc_of_gt h harc higt
    subst hj
    have harc' : IsCutArc c N ℓ (leftPos c N ℓ (r + 1)) (leftPos c N ℓ (r + 2)) :=
      leftPos_isCutArc h (r + 1)
    have hpi : cutProj c N ℓ (cutVertex c N (N + r + 1)) =
        cutProj c N ℓ (cutVertex c N (leftPos c N ℓ (r + 1))) := by
      rw [show N + r + 1 = N + (r + 1) by omega, cutProj_cutVertex_add_eq_leftPos h (r + 1)]
    have hpj : cutProj c N ℓ (cutVertex c N (N + r + 2)) =
        cutProj c N ℓ (cutVertex c N (leftPos c N ℓ (r + 2))) := by
      rw [show N + r + 2 = N + (r + 2) by omega, cutProj_cutVertex_add_eq_leftPos h (r + 2)]
    by_cases hle : leftPos c N ℓ (r + 1) ≤ N
    · have hadj := adj_cutProj_arc_of_le h hN hG harc' hle
      rw [hpi, hpj]
      exact Or.inl hadj
    · have hgt : N < leftPos c N ℓ (r + 1) := Nat.lt_of_not_ge hle
      have h1 : leftPos c N ℓ (r + 1) = N + (r + 1) := leftPos_gt_N_eq h hgt
      have hlt2 : leftPos c N ℓ (r + 1) < leftPos c N ℓ (r + 2) := harc'.1
      have hgt2 : N < leftPos c N ℓ (r + 2) := by omega
      have h2 : leftPos c N ℓ (r + 2) = N + (r + 2) := leftPos_gt_N_eq h hgt2
      have hnone1 : cutProj c N ℓ (cutVertex c N (N + r + 1)) = none := by
        rw [hpi]
        have hcut : cutLeft c N ℓ (r + 1) = .inr r := by
          change cutVertex c N (leftPos c N ℓ (r + 1)) = _
          rw [h1]
          have hNr : N + (r + 1) = N + r + 1 := by omega
          rw [hNr]
          exact cutVertex_add_add_one c N r
        rw [show cutVertex c N (leftPos c N ℓ (r + 1)) = cutLeft c N ℓ (r + 1) from rfl,
          cutProj_cutLeft h (r + 1), hcut]
        rfl
      have hnone2 : cutProj c N ℓ (cutVertex c N (N + r + 2)) = none := by
        rw [hpj]
        have hcut : cutLeft c N ℓ (r + 2) = .inr (r + 1) := by
          change cutVertex c N (leftPos c N ℓ (r + 2)) = _
          rw [h2]
          have hNr : N + (r + 2) = N + (r + 1) + 1 := by omega
          rw [hNr]
          exact cutVertex_add_add_one c N (r + 1)
        rw [show cutVertex c N (leftPos c N ℓ (r + 2)) = cutLeft c N ℓ (r + 2) from rfl,
          cutProj_cutLeft h (r + 2), hcut]
        rfl
      exact Or.inr ⟨hnone1, hnone2⟩

/-- **The projection of the cut graph is a graph homomorphism**, except that both ends of an edge
may be sent to `none`. -/
theorem adj_cutProj (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    {G : SimpleGraph (Option V)} (hG : IsCyclicCornerGraph c N ℓ G) {x y : V ⊕ ℕ}
    (hxy : (cutGraph c N ℓ).Adj x y) :
    G.Adj (cutProj c N ℓ x) (cutProj c N ℓ y) ∨
      (cutProj c N ℓ x = none ∧ cutProj c N ℓ y = none) := by
  rcases hxy with ⟨i, j, harc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact adj_cutProj_arc h hN hG harc
  · rcases adj_cutProj_arc h hN hG harc with hadj | hnone
    · exact Or.inl hadj.symm
    · exact Or.inr ⟨hnone.2, hnone.1⟩

private lemma exists_walk_cutProj (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    {G : SimpleGraph (Option V)} (hG : IsCyclicCornerGraph c N ℓ G)
    {x y : V ⊕ ℕ} (w : (cutGraph c N ℓ).Walk x y) :
    ∃ w' : G.Walk (cutProj c N ℓ x) (cutProj c N ℓ y), w'.length ≤ w.length := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | cons hadj p ih =>
    rename_i u v z
    obtain ⟨w', hw'⟩ := ih
    rcases adj_cutProj h hN hG hadj with hAdj | hnone
    · refine ⟨hAdj.toWalk.append w', ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Adj.length_toWalk]
      rw [SimpleGraph.Walk.length_cons]
      omega
    · have hπ : cutProj c N ℓ u = cutProj c N ℓ v := hnone.1.trans hnone.2.symm
      refine ⟨w'.copy hπ.symm rfl, ?_⟩
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
      omega

/-- The projection of the cut graph does not increase the distances. -/
theorem dist_cutProj_le (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    {G : SimpleGraph (Option V)} (hG : IsCyclicCornerGraph c N ℓ G) (x y : V ⊕ ℕ) :
    G.dist (cutProj c N ℓ x) (cutProj c N ℓ y) ≤ (cutGraph c N ℓ).dist x y := by
  obtain ⟨w, hw⟩ := (connected_cutGraph h).exists_walk_length_eq_dist x y
  obtain ⟨w', hw'⟩ := exists_walk_cutProj h hN hG w
  have h1 : G.dist (cutProj c N ℓ x) (cutProj c N ℓ y) ≤ w'.length := SimpleGraph.dist_le w'
  rw [hw] at hw'
  exact h1.trans hw'

private noncomputable def labelSet (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) : Finset ℤ :=
  (Finset.range (N + 1)).image (fun k => ℓ (c k))

private lemma labelSet_nonempty (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) :
    (labelSet c N ℓ).Nonempty := by
  refine ⟨ℓ (c 0), ?_⟩
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N), rfl⟩

private noncomputable def minLabel (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) : ℤ :=
  (labelSet c N ℓ).min' (labelSet_nonempty c N ℓ)

private lemma minLabel_le (h : IsLabelledContour c N ℓ) (v : V) :
    minLabel c N ℓ ≤ ℓ v := by
  obtain ⟨p, hpN, rfl⟩ := h.exists_eq v
  have hmem : ℓ (c p) ∈ labelSet c N ℓ :=
    Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (Nat.lt_succ_of_le hpN), rfl⟩
  exact Finset.min'_le _ _ hmem

private lemma minLabel_mem (_h : IsLabelledContour c N ℓ) :
    ∃ w : V, ℓ w = minLabel c N ℓ := by
  have hmem := Finset.min'_mem (labelSet c N ℓ) (labelSet_nonempty c N ℓ)
  rcases Finset.mem_image.mp hmem with ⟨k, hk, hk_eq⟩
  exact ⟨c k, hk_eq⟩

private noncomputable def leftBound (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) : ℕ :=
  (ℓ (c 0) - minLabel c N ℓ + 1).toNat

private lemma leftBound_cast (h : IsLabelledContour c N ℓ) :
    ((leftBound c N ℓ : ℕ) : ℤ) = ℓ (c 0) - minLabel c N ℓ + 1 := by
  have hle := minLabel_le h (c 0)
  exact Int.toNat_of_nonneg (by omega)

private lemma leftBound_pos (h : IsLabelledContour c N ℓ) : 1 ≤ leftBound c N ℓ := by
  have hcast := leftBound_cast h
  have hle := minLabel_le h (c 0)
  omega

private lemma leftBound_label (h : IsLabelledContour c N ℓ) :
    ℓ (c 0) - (leftBound c N ℓ : ℤ) = minLabel c N ℓ - 1 := by
  have hcast := leftBound_cast h
  omega

private lemma leftPos_eq_add_of_leftBound_le (h : IsLabelledContour c N ℓ) {s : ℕ}
    (hs : leftBound c N ℓ ≤ s) : leftPos c N ℓ s = N + s := by
  have hlb := leftBound_label h
  have hs' : (leftBound c N ℓ : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hq : ℓ (c 0) - (s : ℤ) ≤ minLabel c N ℓ - 1 := by omega
  have hgt : N < leftPos c N ℓ s := by
    by_contra hle
    have hleN : leftPos c N ℓ s ≤ N := Nat.le_of_not_gt hle
    have hmem := leftPos_mem h s
    rw [cutLabelAt_of_le c N ℓ hleN] at hmem
    have hmin := minLabel_le h (c (leftPos c N ℓ s))
    omega
  exact leftPos_gt_N_eq h hgt

private lemma leftPos_le_N_of_lt_leftBound (h : IsLabelledContour c N ℓ) {s : ℕ}
    (hs : s < leftBound c N ℓ) : leftPos c N ℓ s ≤ N := by
  rw [leftPos_eq_firstHit h s]
  obtain ⟨w, hw⟩ := minLabel_mem h
  obtain ⟨p, hpN, rfl⟩ := h.exists_eq w
  have hs' : (s : ℤ) < (leftBound c N ℓ : ℤ) := by exact_mod_cast hs
  have hq : minLabel c N ℓ ≤ ℓ (c 0) - (s : ℤ) := by
    have := leftBound_cast h
    omega
  have hlam_p : cutLabelAt c N ℓ p ≤ ℓ (c 0) - (s : ℤ) := by
    rw [cutLabelAt_of_le c N ℓ hpN, hw]
    exact hq
  exact le_trans (firstHit_min (p := 0) (q := ℓ (c 0) - (s : ℤ)) (k := p)
    (Nat.zero_le p) hlam_p) hpN

private lemma cutLeft_leftBound_eq_cutRight (h : IsLabelledContour c N ℓ) :
    cutLeft c N ℓ (leftBound c N ℓ) = cutRight c N (leftBound c N ℓ) := by
  change cutVertex c N (leftPos c N ℓ (leftBound c N ℓ)) =
    cutVertex c N (N + leftBound c N ℓ)
  rw [leftPos_eq_add_of_leftBound_le h le_rfl]

private lemma cutProj_cutLeft_leftBound (h : IsLabelledContour c N ℓ) :
    cutProj c N ℓ (cutLeft c N ℓ (leftBound c N ℓ)) = none := by
  have hpos := leftBound_pos h
  obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero
    (show leftBound c N ℓ ≠ 0 by omega)
  have hcut : cutLeft c N ℓ (leftBound c N ℓ) = .inr s' := by
    change cutVertex c N (leftPos c N ℓ (leftBound c N ℓ)) = _
    rw [leftPos_eq_add_of_leftBound_le h le_rfl]
    have hN : N + leftBound c N ℓ = N + s' + 1 := by omega
    rw [hN]
    exact cutVertex_add_add_one c N s'
  rw [hcut]
  change (cutLeft c N ℓ (s' + 1)).getLeft? = none
  have hsub : s' + 1 = leftBound c N ℓ := by omega
  rw [hsub, hcut]
  rfl

private lemma cutProj_cutLeft_of_lt_leftBound (h : IsLabelledContour c N ℓ) {s : ℕ}
    (hs : s < leftBound c N ℓ) :
    cutProj c N ℓ (cutLeft c N ℓ s) = some (c (leftPos c N ℓ s)) := by
  have hle := leftPos_le_N_of_lt_leftBound h hs
  have hcut : cutLeft c N ℓ s = .inl (c (leftPos c N ℓ s)) := by
    change cutVertex c N (leftPos c N ℓ s) = _
    exact cutVertex_of_le c N hle
  rw [hcut]
  rfl

private noncomputable def labelOpt (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) : Option V → ℤ
  | some v => ℓ v
  | none => minLabel c N ℓ - 1

private lemma labelOpt_cutProj_cutLeft (h : IsLabelledContour c N ℓ) {s : ℕ}
    (hs : s ≤ leftBound c N ℓ) :
    labelOpt c N ℓ (cutProj c N ℓ (cutLeft c N ℓ s)) = ℓ (c 0) - (s : ℤ) := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · rw [cutProj_cutLeft_of_lt_leftBound h hlt]
    have hle := leftPos_le_N_of_lt_leftBound h hlt
    have hlab := leftPos_mem h s
    rw [cutLabelAt_of_le c N ℓ hle] at hlab
    simpa [labelOpt] using hlab
  · rw [heq, cutProj_cutLeft_leftBound h]
    change minLabel c N ℓ - 1 = ℓ (c 0) - (leftBound c N ℓ : ℤ)
    have := leftBound_cast h
    omega

private def IsLeftPoint (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (u : Option V) : Prop :=
  ∃ s : ℕ, s ≤ leftBound c N ℓ ∧ u = cutProj c N ℓ (cutLeft c N ℓ s)

private lemma isLeftPoint_some_c0 (h : IsLabelledContour c N ℓ) :
    IsLeftPoint c N ℓ (some (c 0)) := by
  refine ⟨0, Nat.zero_le _, ?_⟩
  have hcut : cutLeft c N ℓ 0 = .inl (c 0) := by
    change cutVertex c N (leftPos c N ℓ 0) = _
    rw [leftPos_zero h]
    exact cutVertex_of_le c N (Nat.zero_le N)
  rw [hcut]
  rfl

private lemma isLeftPoint_none (h : IsLabelledContour c N ℓ) :
    IsLeftPoint c N ℓ none :=
  ⟨leftBound c N ℓ, le_rfl, (cutProj_cutLeft_leftBound h).symm⟩

private lemma isLeftPoint_cutProj_cutLeft (h : IsLabelledContour c N ℓ) (s : ℕ) :
    IsLeftPoint c N ℓ (cutProj c N ℓ (cutLeft c N ℓ s)) := by
  by_cases hs : s ≤ leftBound c N ℓ
  · exact ⟨s, hs, rfl⟩
  · have hgt : leftBound c N ℓ < s := Nat.lt_of_not_ge hs
    have hpos := leftBound_pos h
    have hs1 : 1 ≤ s := by omega
    obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    have hcut : cutLeft c N ℓ s = .inr s' := by
      change cutVertex c N (leftPos c N ℓ s) = _
      rw [leftPos_eq_add_of_leftBound_le h hgt.le]
      have hN : N + s = N + s' + 1 := by omega
      rw [hN]
      exact cutVertex_add_add_one c N s'
    have hproj : cutProj c N ℓ (cutLeft c N ℓ s) = none := by
      rw [hcut]
      change (cutLeft c N ℓ (s' + 1)).getLeft? = none
      have hsub : s' + 1 = s := by omega
      rw [hsub, hcut]
      rfl
    rw [hproj]
    exact isLeftPoint_none h

private lemma exists_leftPoint_rep (h : IsLabelledContour c N ℓ) {u : Option V}
    (hu : IsLeftPoint c N ℓ u) :
    ∃ s ≤ leftBound c N ℓ, u = cutProj c N ℓ (cutLeft c N ℓ s) ∧
      labelOpt c N ℓ u = ℓ (c 0) - (s : ℤ) := by
  obtain ⟨s, hs, rfl⟩ := hu
  exact ⟨s, hs, rfl, labelOpt_cutProj_cutLeft h hs⟩

private lemma abs_labelOpt_sub_eq_one_of_target (h : IsLabelledContour c N ℓ)
    {i : ℕ} {b : Option V} (htarget : IsCyclicTarget c N ℓ i b) :
    |labelOpt c N ℓ (some (c i)) - labelOpt c N ℓ b| = 1 := by
  cases b with
  | none =>
    have hmin : ℓ (c i) = minLabel c N ℓ := by
      obtain ⟨w, hw⟩ := minLabel_mem h
      exact le_antisymm (by rw [← hw]; exact htarget w) (minLabel_le h (c i))
    change |ℓ (c i) - (minLabel c N ℓ - 1)| = 1
    rw [hmin]
    have : minLabel c N ℓ - (minLabel c N ℓ - 1) = 1 := by omega
    rw [this, abs_one]
  | some v =>
    obtain ⟨m, hm, hcm, hlab, hminc⟩ := htarget
    change |ℓ (c i) - ℓ v| = 1
    have : ℓ (c i) - ℓ v = 1 := by omega
    rw [this, abs_one]

private lemma abs_labelOpt_sub_eq_one_of_adj (h : IsLabelledContour c N ℓ)
    {G : SimpleGraph (Option V)} (hG : IsCyclicCornerGraph c N ℓ G) {a b : Option V}
    (hab : G.Adj a b) : |labelOpt c N ℓ a - labelOpt c N ℓ b| = 1 := by
  have hcases := (hG a b).1 hab
  rcases hcases with ⟨i, hiN, ⟨rfl, ht⟩ | ⟨rfl, ht⟩⟩
  · exact abs_labelOpt_sub_eq_one_of_target h ht
  · rw [abs_sub_comm]
    exact abs_labelOpt_sub_eq_one_of_target h ht

private lemma walk_labelOpt_le (h : IsLabelledContour c N ℓ)
    {G : SimpleGraph (Option V)} (hG : IsCyclicCornerGraph c N ℓ G) :
    ∀ {a b : Option V} (P : G.Walk a b),
      |labelOpt c N ℓ a - labelOpt c N ℓ b| ≤ (P.length : ℤ) := by
  intro a b P
  induction P with
  | nil => simp
  | cons hadj P ih =>
    rename_i u v w
    have h1 := abs_labelOpt_sub_eq_one_of_adj h hG hadj
    have htri : |labelOpt c N ℓ u - labelOpt c N ℓ w| ≤
        |labelOpt c N ℓ u - labelOpt c N ℓ v| +
          |labelOpt c N ℓ v - labelOpt c N ℓ w| := by
      have heq : labelOpt c N ℓ u - labelOpt c N ℓ w =
          (labelOpt c N ℓ u - labelOpt c N ℓ v) +
            (labelOpt c N ℓ v - labelOpt c N ℓ w) := by omega
      rw [heq]
      exact abs_add_le _ _
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    omega

private lemma adj_cutGraph_of_adj_of_not_left (h : IsLabelledContour c N ℓ)
    {G : SimpleGraph (Option V)} (hG : IsCyclicCornerGraph c N ℓ G) {u v : V}
    (hu : ¬ IsLeftPoint c N ℓ (some u)) (hv : ¬ IsLeftPoint c N ℓ (some v))
    (huv : G.Adj (some u) (some v)) : (cutGraph c N ℓ).Adj (.inl u) (.inl v) := by
  have key : ∀ u v : V, ¬ IsLeftPoint c N ℓ (some v) → G.Adj (some u) (some v) →
      (∃ i < N, u = c i ∧ IsCyclicTarget c N ℓ i (some v)) →
      (cutGraph c N ℓ).Adj (.inl u) (.inl v) := by
    rintro u v hv _ ⟨i, hiN, rfl, htarget⟩
    set j : ℕ := firstHit c N ℓ i (cutLabelAt c N ℓ i - 1)
    have hvj : some v = cutProj c N ℓ (cutVertex c N j) :=
      eq_cutProj_firstHit_of_cyclicTarget h hiN htarget
    have hjN : j ≤ N := by
      by_contra hle
      have hgt : N < j := Nat.lt_of_not_ge hle
      have hleft : IsLeftPoint c N ℓ (some v) := by
        rw [hvj, cutProj_cutVertex_of_gt h hgt, ← cutProj_cutLeft h (j - N)]
        exact isLeftPoint_cutProj_cutLeft h (j - N)
      exact hv hleft
    have hv_eq : v = c j := by
      have : some v = some (c j) := by
        rw [hvj, cutVertex_of_le c N hjN]
        rfl
      exact Option.some.inj this
    have harc : IsCutArc c N ℓ i j := isCutArc_firstHit h i
    refine ⟨i, j, harc, Or.inl ⟨?_, ?_⟩⟩
    · exact cutVertex_of_le c N hiN.le
    · rw [cutVertex_of_le c N hjN, ← hv_eq]
  have hcases := (hG (some u) (some v)).1 huv
  rcases hcases with ⟨i, hiN, ⟨hu', ht⟩ | ⟨hv', ht⟩⟩
  · exact key u v hv huv ⟨i, hiN, Option.some.inj hu', ht⟩
  · have := key v u hu huv.symm ⟨i, hiN, Option.some.inj hv', ht⟩
    exact this.symm

private lemma exists_walk_of_not_left (h : IsLabelledContour c N ℓ)
    {G : SimpleGraph (Option V)} (hG : IsCyclicCornerGraph c N ℓ G) :
    ∀ {a b : Option V} (Q : G.Walk a b),
      (∀ k, k ≤ Q.length → ¬ IsLeftPoint c N ℓ (Q.getVert k)) →
      ∀ (u v : V), a = some u → b = some v →
      ∃ W : (cutGraph c N ℓ).Walk (.inl u) (.inl v), W.length = Q.length := by
  intro a b Q
  induction Q with
  | nil =>
    intro _ u v ha hb
    subst ha
    have huv : u = v := Option.some.inj hb
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons hadj Q' ih =>
    rename_i a0 z b0
    intro hQ u v ha hb
    subst ha
    have hna : ¬ IsLeftPoint c N ℓ (some u) := by
      have := hQ 0 (by simp)
      rwa [SimpleGraph.Walk.getVert_zero] at this
    have hz : ¬ IsLeftPoint c N ℓ z := by
      have := hQ 1 (by simp [SimpleGraph.Walk.length_cons])
      rwa [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at this
    cases z with
    | none => exact False.elim (hz (isLeftPoint_none h))
    | some w =>
      have hQ' : ∀ k, k ≤ Q'.length → ¬ IsLeftPoint c N ℓ (Q'.getVert k) := by
        intro k hk
        have := hQ (k + 1) (by rw [SimpleGraph.Walk.length_cons]; omega)
        rwa [SimpleGraph.Walk.getVert_cons_succ] at this
      obtain ⟨W', hW'⟩ := ih hQ' w v rfl hb
      have hadj_cut := adj_cutGraph_of_adj_of_not_left h hG hna hz hadj
      refine ⟨hadj_cut.toWalk.append W', ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Adj.length_toWalk, hW',
        SimpleGraph.Walk.length_cons]
      omega

private lemma exists_lift_of_left_tail (h : IsLabelledContour c N ℓ) (_hN : 0 < N)
    {G : SimpleGraph (Option V)} (hG : IsCyclicCornerGraph c N ℓ G)
    {u : Option V} {v : V} {Q : G.Walk u (some v)}
    (hu : IsLeftPoint c N ℓ u)
    (htail : ∀ k, 1 ≤ k → k ≤ Q.length → ¬ IsLeftPoint c N ℓ (Q.getVert k)) :
    ∃ s ≤ leftBound c N ℓ,
      (u = cutProj c N ℓ (cutLeft c N ℓ s)) ∧
      ((∃ W : (cutGraph c N ℓ).Walk (cutLeft c N ℓ s) (.inl v), W.length = Q.length) ∨
       (∃ W : (cutGraph c N ℓ).Walk (cutRight c N s) (.inl v), W.length = Q.length)) := by
  cases Q with
  | nil =>
    obtain ⟨s, hsle, hus, _⟩ := exists_leftPoint_rep h hu
    have hslt : s < leftBound c N ℓ := by
      by_contra hge
      have hge' : leftBound c N ℓ ≤ s := Nat.le_of_not_gt hge
      have hseq : s = leftBound c N ℓ := le_antisymm hsle hge'
      have hbad : (some v : Option V) = none := by
        rw [hus, hseq, cutProj_cutLeft_leftBound h]
      cases hbad
    have hproj := cutProj_cutLeft_of_lt_leftBound h hslt
    have hv_eq : v = c (leftPos c N ℓ s) := by
      have : some v = some (c (leftPos c N ℓ s)) := by
        rw [hus]
        exact hproj
      exact Option.some.inj this
    have hcut : cutLeft c N ℓ s = .inl v := by
      have hle := leftPos_le_N_of_lt_leftBound h hslt
      have hcut0 : cutLeft c N ℓ s = .inl (c (leftPos c N ℓ s)) := by
        change cutVertex c N (leftPos c N ℓ s) = _
        exact cutVertex_of_le c N hle
      rw [hcut0, hv_eq]
    refine ⟨s, hsle, hus, Or.inl ⟨SimpleGraph.Walk.nil.copy rfl hcut, ?_⟩⟩
    simp
  | cons hadj Q' =>
    rename_i z
    have hz_nonleft : ¬ IsLeftPoint c N ℓ z := by
      have := htail 1 le_rfl (by rw [SimpleGraph.Walk.length_cons]; omega)
      rwa [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at this
    cases z with
    | none => exact False.elim (hz_nonleft (isLeftPoint_none h))
    | some w =>
      have hQ'nl : ∀ k, k ≤ Q'.length → ¬ IsLeftPoint c N ℓ (Q'.getVert k) := by
        intro k hk
        rcases k with _ | k
        · rw [SimpleGraph.Walk.getVert_zero]
          exact hz_nonleft
        · have hlt : k + 1 + 1 ≤ (SimpleGraph.Walk.cons hadj Q').length := by
            rw [SimpleGraph.Walk.length_cons]
            omega
          have h := htail (k + 1 + 1) (by omega) hlt
          rwa [SimpleGraph.Walk.getVert_cons_succ] at h
      obtain ⟨W', hW'⟩ := exists_walk_of_not_left h hG Q' hQ'nl w v rfl rfl
      obtain ⟨s, hsle, hus, hlabel⟩ := exists_leftPoint_rep h hu
      cases u with
      | none =>
        have hseq : s = leftBound c N ℓ := by
          by_contra hne
          have hslt : s < leftBound c N ℓ := by omega
          have hproj := cutProj_cutLeft_of_lt_leftBound h hslt
          have hbad : (none : Option V) = some (c (leftPos c N ℓ s)) := by
            rw [hus]; exact hproj
          cases hbad
        have hGcase := (hG none (some w)).1 hadj
        rcases hGcase with ⟨i, hiN, h1 | h1⟩
        · rcases h1 with ⟨hbad, _⟩
          cases hbad
        · rcases h1 with ⟨hw', htarget⟩
          have hw_eq : w = c i := Option.some.inj hw'
          set j : ℕ := firstHit c N ℓ i (cutLabelAt c N ℓ i - 1)
          have hnone_proj : none = cutProj c N ℓ (cutVertex c N j) :=
            eq_cutProj_firstHit_of_cyclicTarget h hiN htarget
          have hjgt : N < j := by
            by_contra hle
            have hjle : j ≤ N := Nat.le_of_not_gt hle
            rw [cutVertex_of_le c N hjle] at hnone_proj
            change none = some (c j) at hnone_proj
            cases hnone_proj
          have hmin : ℓ (c i) = minLabel c N ℓ := by
            obtain ⟨w0, hw0⟩ := minLabel_mem h
            exact le_antisymm (by rw [← hw0]; exact htarget w0) (minLabel_le h (c i))
          have hj_eq : j = N + leftBound c N ℓ := by
            have harc := isCutArc_firstHit h i
            have hlamj : cutLabelAt c N ℓ j = cutLabelAt c N ℓ i - 1 := harc.2.1
            have hlami : cutLabelAt c N ℓ i = ℓ (c i) := cutLabelAt_of_le c N ℓ hiN.le
            have hj_eq' : j = N + (j - N) := by omega
            have hlam_j : cutLabelAt c N ℓ j = ℓ (c 0) - ((j - N : ℕ) : ℤ) := by
              conv_lhs => rw [hj_eq']
              rw [h.cutLabelAt_add (j - N)]
            have h1 : ℓ (c 0) - ((j - N : ℕ) : ℤ) = minLabel c N ℓ - 1 := by
              rw [← hlam_j, hlamj, hlami, hmin]
            have hcast := leftBound_cast h
            have : ((j - N : ℕ) : ℤ) = (leftBound c N ℓ : ℤ) := by omega
            have hnat : (j - N : ℕ) = leftBound c N ℓ := by exact_mod_cast this
            omega
          have hadj_cut : (cutGraph c N ℓ).Adj (cutRight c N s) (.inl w) := by
            have harc := isCutArc_firstHit h i
            refine ⟨i, j, harc, Or.inr ⟨?_, ?_⟩⟩
            · rw [cutVertex_of_le c N hiN.le, hw_eq]
            · rw [hj_eq, ← hseq]
              rfl
          refine ⟨s, hsle, hus, Or.inr ⟨hadj_cut.toWalk.append W', ?_⟩⟩
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Adj.length_toWalk, hW',
            SimpleGraph.Walk.length_cons]
          omega
      | some u0 =>
        have hslt : s < leftBound c N ℓ := by
          by_contra hge
          have hge' : leftBound c N ℓ ≤ s := Nat.le_of_not_gt hge
          have hseq : s = leftBound c N ℓ := le_antisymm hsle hge'
          have hbad : (some u0 : Option V) = none := by
            rw [hus, hseq, cutProj_cutLeft_leftBound h]
          cases hbad
        have hproj_s := cutProj_cutLeft_of_lt_leftBound h hslt
        have hu0_eq : u0 = c (leftPos c N ℓ s) := by
          have : some u0 = some (c (leftPos c N ℓ s)) := by
            rw [hus]; exact hproj_s
          exact Option.some.inj this
        have hcut_s : cutLeft c N ℓ s = .inl u0 := by
          have hle := leftPos_le_N_of_lt_leftBound h hslt
          have hcut0 : cutLeft c N ℓ s = .inl (c (leftPos c N ℓ s)) := by
            change cutVertex c N (leftPos c N ℓ s) = _
            exact cutVertex_of_le c N hle
          rw [hcut0, ← hu0_eq]
        -- helper: the first edge lifts to Adj (cutLeft s) (inl w) or Adj (cutRight s) (inl w)
        have hfirst : (∃ W0 : (cutGraph c N ℓ).Walk (cutLeft c N ℓ s) (.inl w),
            W0.length = 1) ∨
            (∃ W0 : (cutGraph c N ℓ).Walk (cutRight c N s) (.inl w), W0.length = 1) := by
          have hGcase := (hG (some u0) (some w)).1 hadj
          rcases hGcase with ⟨i, hiN, h1 | h1⟩
          · -- edge drawn from corner of u0, target some w (non-left)
            rcases h1 with ⟨hu0i, htarget⟩
            have hu0i' : u0 = c i := Option.some.inj hu0i
            set j : ℕ := firstHit c N ℓ i (cutLabelAt c N ℓ i - 1)
            have hwj : some w = cutProj c N ℓ (cutVertex c N j) :=
              eq_cutProj_firstHit_of_cyclicTarget h hiN htarget
            have hjN : j ≤ N := by
              by_contra hle
              have hgt : N < j := Nat.lt_of_not_ge hle
              have hleft : IsLeftPoint c N ℓ (some w) := by
                rw [hwj, cutProj_cutVertex_of_gt h hgt, ← cutProj_cutLeft h (j - N)]
                exact isLeftPoint_cutProj_cutLeft h (j - N)
              exact hz_nonleft hleft
            have hw_eq : w = c j := by
              have : some w = some (c j) := by
                rw [hwj, cutVertex_of_le c N hjN]
                rfl
              exact Option.some.inj this
            have harc := isCutArc_firstHit h i
            have hadj_cut : (cutGraph c N ℓ).Adj (.inl u0) (.inl w) := by
              refine ⟨i, j, harc, Or.inl ⟨?_, ?_⟩⟩
              · rw [cutVertex_of_le c N hiN.le, ← hu0i']
              · rw [cutVertex_of_le c N hjN, ← hw_eq]
            refine Or.inl ⟨?_, ?_⟩
            · exact hadj_cut.toWalk.copy hcut_s.symm rfl
            · rw [SimpleGraph.Walk.length_copy, SimpleGraph.Adj.length_toWalk]
          · -- edge drawn from corner of w, target some u0
            rcases h1 with ⟨hw', htarget⟩
            have hw_eq : w = c i := Option.some.inj hw'
            set j : ℕ := firstHit c N ℓ i (cutLabelAt c N ℓ i - 1)
            have hu0j : some u0 = cutProj c N ℓ (cutVertex c N j) :=
              eq_cutProj_firstHit_of_cyclicTarget h hiN htarget
            by_cases hjN : j ≤ N
            · have hu0_eqj : u0 = c j := by
                have : some u0 = some (c j) := by
                  rw [hu0j, cutVertex_of_le c N hjN]
                  rfl
                exact Option.some.inj this
              have harc := isCutArc_firstHit h i
              have hadj_cut : (cutGraph c N ℓ).Adj (.inl u0) (.inl w) := by
                have h1 : (cutGraph c N ℓ).Adj (.inl (c i)) (.inl (c j)) :=
                  ⟨i, j, harc, Or.inl ⟨cutVertex_of_le c N hiN.le, cutVertex_of_le c N hjN⟩⟩
                rw [hu0_eqj, hw_eq]
                exact h1.symm
              refine Or.inl ⟨?_, ?_⟩
              · exact hadj_cut.toWalk.copy hcut_s.symm rfl
              · rw [SimpleGraph.Walk.length_copy, SimpleGraph.Adj.length_toWalk]
            · have hjgt : N < j := Nat.lt_of_not_ge hjN
              set s' : ℕ := j - N
              have hu0_proj : some u0 = cutProj c N ℓ (cutLeft c N ℓ s') := by
                rw [hu0j, cutProj_cutVertex_of_gt h hjgt, ← cutProj_cutLeft h s']
              have hs'lt : s' < leftBound c N ℓ := by
                by_contra hge
                have hge' : leftBound c N ℓ ≤ s' := Nat.le_of_not_gt hge
                have hpos := leftBound_pos h
                obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
                  (show s' ≠ 0 by omega)
                have hcut' : cutLeft c N ℓ s' = .inr k := by
                  change cutVertex c N (leftPos c N ℓ s') = _
                  rw [leftPos_eq_add_of_leftBound_le h hge']
                  have hN' : N + s' = N + k + 1 := by omega
                  rw [hN']
                  exact cutVertex_add_add_one c N k
                have hn : cutProj c N ℓ (cutLeft c N ℓ s') = none := by
                  rw [hcut']
                  change (cutLeft c N ℓ (k + 1)).getLeft? = none
                  have hsub : k + 1 = s' := by omega
                  rw [hsub, hcut']
                  rfl
                have hbad : (some u0 : Option V) = none := by
                  rw [hu0_proj, hn]
                cases hbad
              have hlabel_s' : labelOpt c N ℓ (some u0) = ℓ (c 0) - (s' : ℤ) := by
                rw [hu0_proj]
                exact labelOpt_cutProj_cutLeft h hs'lt.le
              have hs'eq : s' = s := by
                have : (s' : ℤ) = (s : ℤ) := by omega
                exact_mod_cast this
              have hj_eq : j = N + s := by
                have hjq : j = N + s' := by omega
                rw [hjq, hs'eq]
              have harc := isCutArc_firstHit h i
              have hadj_cut : (cutGraph c N ℓ).Adj (cutRight c N s) (.inl w) := by
                refine ⟨i, j, harc, Or.inr ⟨?_, ?_⟩⟩
                · rw [cutVertex_of_le c N hiN.le, hw_eq]
                · rw [hj_eq]
                  rfl
              refine Or.inr ⟨?_, ?_⟩
              · exact hadj_cut.toWalk
              · rw [SimpleGraph.Adj.length_toWalk]
        rcases hfirst with ⟨W0, hW0⟩ | ⟨W0, hW0⟩
        · refine ⟨s, hsle, hus, Or.inl ⟨W0.append W', ?_⟩⟩
          rw [SimpleGraph.Walk.length_append, hW0, hW', SimpleGraph.Walk.length_cons]
          omega
        · refine ⟨s, hsle, hus, Or.inr ⟨W0.append W', ?_⟩⟩
          rw [SimpleGraph.Walk.length_append, hW0, hW', SimpleGraph.Walk.length_cons]
          omega

/-- **Cutting does not change the distances to the root.** -/
theorem dist_cutGraph_root (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    {G : SimpleGraph (Option V)} (hG : IsCyclicCornerGraph c N ℓ G) (v : V) :
    (cutGraph c N ℓ).dist (.inl (c 0)) (.inl v) = G.dist (some (c 0)) (some v) := by
  have hlower : G.dist (some (c 0)) (some v) ≤
      (cutGraph c N ℓ).dist (.inl (c 0)) (.inl v) := by
    have h1 := dist_cutProj_le h hN hG (.inl (c 0)) (.inl v)
    simpa [cutProj] using h1
  have hupper : (cutGraph c N ℓ).dist (.inl (c 0)) (.inl v) ≤
      G.dist (some (c 0)) (some v) := by
    have hreach : G.Reachable (some (c 0)) (some v) := by
      obtain ⟨w, _⟩ := (connected_cutGraph h).exists_walk_length_eq_dist (.inl (c 0)) (.inl v)
      obtain ⟨w', _⟩ := exists_walk_cutProj h hN hG w
      exact ⟨w'⟩
    obtain ⟨P, hP⟩ := hreach.exists_walk_length_eq_dist
    classical
    let S : Finset ℕ := (Finset.range (P.length + 1)).filter
      (fun k => IsLeftPoint c N ℓ (P.getVert k))
    have h0mem : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.zero_lt_succ P.length, ?_⟩
      rw [SimpleGraph.Walk.getVert_zero]
      exact isLeftPoint_some_c0 h
    have hSne : S.Nonempty := ⟨0, h0mem⟩
    let t : ℕ := S.max' hSne
    have htS : t ∈ S := Finset.max'_mem S hSne
    have htle : t ≤ P.length := by
      have hmem := (Finset.mem_filter.mp htS).1
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
    have htleft : IsLeftPoint c N ℓ (P.getVert t) := (Finset.mem_filter.mp htS).2
    have hmax : ∀ k, t < k → k ≤ P.length → ¬ IsLeftPoint c N ℓ (P.getVert k) := by
      intro k htk hkP hkleft
      have hkS : k ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le hkP, hkleft⟩
      have hle := Finset.le_max' S k hkS
      omega
    let Q : G.Walk (P.getVert t) (some v) := P.drop t
    have hQlen : Q.length = P.length - t := by
      rw [SimpleGraph.Walk.drop_length]
    have hQtail : ∀ k, 1 ≤ k → k ≤ Q.length → ¬ IsLeftPoint c N ℓ (Q.getVert k) := by
      intro k hk1 hkQ
      have hkQ' : k ≤ P.length - t := by rwa [hQlen] at hkQ
      have hget : Q.getVert k = P.getVert (t + k) := SimpleGraph.Walk.drop_getVert P t k
      rw [hget]
      have htk : t < t + k := by omega
      have hle : t + k ≤ P.length := by omega
      exact hmax (t + k) htk hle
    obtain ⟨s, hsle, hu_eq, hlift⟩ := exists_lift_of_left_tail h hN hG htleft hQtail
    have hlabel_t : labelOpt c N ℓ (P.getVert t) = ℓ (c 0) - (s : ℤ) := by
      rw [hu_eq]
      exact labelOpt_cutProj_cutLeft h hsle
    have hlabel_0 : labelOpt c N ℓ (some (c 0)) = ℓ (c 0) := rfl
    have hwalk := walk_labelOpt_le h hG (P.take t)
    have htake_len : (P.take t).length = t := by
      rw [SimpleGraph.Walk.take_length, min_eq_left htle]
    have hst : (s : ℤ) ≤ (t : ℤ) := by
      have h1 := hwalk
      rw [htake_len, hlabel_0, hlabel_t] at h1
      have h2 : |ℓ (c 0) - (ℓ (c 0) - (s : ℤ))| = (s : ℤ) := by
        have : ℓ (c 0) - (ℓ (c 0) - (s : ℤ)) = (s : ℤ) := by omega
        rw [this, abs_of_nonneg (Nat.cast_nonneg s)]
      rwa [h2] at h1
    have hst_nat : s ≤ t := by exact_mod_cast hst
    have hclose : ∃ W : (cutGraph c N ℓ).Walk (.inl (c 0)) (.inl v), W.length ≤ P.length := by
      rcases hlift with ⟨W, hWlen⟩ | ⟨W, hWlen⟩
      · obtain ⟨W0, hW0⟩ := exists_walk_cutLeft h 0 s
        have hroot : cutLeft c N ℓ 0 = .inl (c 0) := by
          change cutVertex c N (leftPos c N ℓ 0) = _
          rw [leftPos_zero h]
          exact cutVertex_of_le c N (Nat.zero_le N)
        refine ⟨(W0.copy hroot (by rw [Nat.zero_add])).append W, ?_⟩
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hW0, hWlen, hQlen]
        omega
      · obtain ⟨W0, hW0⟩ := exists_walk_cutRight h 0 s
        have hroot : cutRight c N 0 = .inl (c 0) := by
          rw [cutRight_zero, h.last]
        refine ⟨(W0.copy hroot (by rw [Nat.zero_add])).append W, ?_⟩
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hW0, hWlen, hQlen]
        omega
    obtain ⟨W, hW⟩ := hclose
    have hdist_le : (cutGraph c N ℓ).dist (.inl (c 0)) (.inl v) ≤ W.length :=
      SimpleGraph.dist_le W
    exact hdist_le.trans (hW.trans (le_of_eq hP))
  exact le_antisymm hupper hlower

private lemma adj_cutGraph_of_adj_some (h : IsLabelledContour c N ℓ)
    {G : SimpleGraph (Option V)}
    (hG : IsCyclicCornerGraph c N ℓ G) {k : ℕ} (hk : k ≤ N)
    (hmin : ∀ v, ℓ (c k) ≤ ℓ v) {u v : V}
    (hu : ∀ p ≤ N, c p = u → p < k) (hv : ∀ p ≤ N, c p = v → p < k)
    (huv : G.Adj (some u) (some v)) :
    (cutGraph c N ℓ).Adj (.inl u) (.inl v) := by
  -- it suffices to handle the orientation where the edge is drawn from u to v
  have key : ∀ u v : V, (∀ p ≤ N, c p = u → p < k) → (∀ p ≤ N, c p = v → p < k) →
      G.Adj (some u) (some v) →
      (∃ i < N, u = c i ∧ IsCyclicTarget c N ℓ i (some v)) →
      (cutGraph c N ℓ).Adj (.inl u) (.inl v) := by
    rintro u v hu hv huv ⟨i, hiN, rfl, htarget⟩
    rcases htarget with ⟨m, hmIcc, hcm, hlab, hminc⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hmIcc).2
    have hik : i < k := hu i hiN.le rfl
    have hck : ℓ (c k) ≤ ℓ v := hmin v
    have hlt : ℓ (c k) < ℓ (c i) := by
      have hv' : ℓ v = ℓ (c i) - 1 := hlab
      omega
    have hmle : m ≤ k - i := by
      by_contra hmlt
      have hkm : k - i < m := by omega
      have hmem := hminc (k - i) hkm
      have hmod : (i + (k - i)) % N = k % N := by rw [Nat.add_sub_of_le hik.le]
      have hckeq : c ((i + (k - i)) % N) = c k := by
        rw [hmod]
        rcases eq_or_lt_of_le hk with hkN | hkN
        · rw [hkN, Nat.mod_self, ← h.last]
        · rw [Nat.mod_eq_of_lt hkN]
      rw [hckeq] at hmem
      omega
    have him : i + m ≤ N := by omega
    have hneN : i + m ≠ N := by
      intro hEq
      have hkN : k = N := by omega
      have hvN : c N = v := by
        have hmod : (i + m) % N = 0 := by rw [hEq, Nat.mod_self]
        rw [h.last, ← hcm, hmod]
      have := hv N le_rfl hvN
      omega
    have himN : i + m < N := lt_of_le_of_ne him hneN
    have hmod : (i + m) % N = i + m := Nat.mod_eq_of_lt himN
    have harc : IsCutArc c N ℓ i (i + m) := by
      refine ⟨by omega, ?_, ?_⟩
      · rw [cutLabelAt_of_le c N ℓ himN.le, cutLabelAt_of_le c N ℓ hiN.le, ← hmod, hcm, hlab]
      · intro p hip hpi
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hip
        have hjlt : j < m := by omega
        have hpN : i + j < N := by omega
        have hmodp : (i + j) % N = i + j := Nat.mod_eq_of_lt hpN
        rw [cutLabelAt_of_le c N ℓ (p := i + j) hpN.le, cutLabelAt_of_le c N ℓ (p := i) hiN.le]
        have hmem := hminc j hjlt
        rwa [hmodp] at hmem
    refine ⟨i, i + m, harc, Or.inl ⟨?_, ?_⟩⟩
    · exact cutVertex_of_le c N hiN.le
    · rw [cutVertex_of_le c N himN.le, ← hmod, hcm]
  have hcases := (hG (some u) (some v)).1 huv
  rcases hcases with ⟨i, hiN, ⟨hu', ht⟩ | ⟨hv', ht⟩⟩
  · exact key u v hu hv huv ⟨i, hiN, Option.some.inj hu', ht⟩
  · have := key v u hv hu huv.symm ⟨i, hiN, Option.some.inj hv', ht⟩
    exact this.symm

/-- **Edges that are not cut.** Let `k` be a position with a minimal label. An edge of the
cyclic graph between two vertices all of whose corners are before `k` is an edge of the cut
graph. -/
theorem adj_cutGraph_of_adj (h : IsLabelledContour c N ℓ) {G : SimpleGraph (Option V)}
    (hG : IsCyclicCornerGraph c N ℓ G) {k : ℕ} (hk : k ≤ N) (hmin : ∀ v, ℓ (c k) ≤ ℓ v)
    {u v : V} (hu : ∀ p ≤ N, c p = u → p < k) (hv : ∀ p ≤ N, c p = v → p < k)
    (huv : G.Adj (some u) (some v)) : (cutGraph c N ℓ).Adj (.inl u) (.inl v) :=
  adj_cutGraph_of_adj_some h hG hk hmin hu hv huv

end IsLabelledContour

end BrownianMap

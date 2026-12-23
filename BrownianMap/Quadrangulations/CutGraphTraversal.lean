/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CutGraphDistance
public import BrownianMap.Quadrangulations.CutGraphCrossing
public import BrownianMap.Quadrangulations.ContourBlock
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

/-!
# Traversals of the cut graph

Bounds for the distances between the two boundaries of the cut graph at all levels, the labels at
the entry into a block, and a lower bound for the length of a walk that crosses many blocks.
-/

@[expose] public section

namespace BrownianMap

variable {V W : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}

private lemma dist_add_eq_of_mem_support {α : Type*} {G : SimpleGraph α}
    (hconn : G.Connected) {x y z : α} {P : G.Walk x y}
    (hP : P.length = G.dist x y) (hz : z ∈ P.support) :
    G.dist x z + G.dist z y = G.dist x y := by
  obtain ⟨q, r, rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hz
  have hlen : q.length + r.length = G.dist x y := by
    rw [← hP, SimpleGraph.Walk.length_append]
  have hq : G.dist x z ≤ q.length := SimpleGraph.dist_le q
  have hr : G.dist z y ≤ r.length := SimpleGraph.dist_le r
  have htri : G.dist x y ≤ G.dist x z + G.dist z y := hconn.dist_triangle
  omega

private lemma dist_comm_add_le_of_geodesics {α : Type*} {G : SimpleGraph α}
    (hconn : G.Connected) {a b c d z : α} {P : G.Walk a b} {Q : G.Walk c d}
    (hP : P.length = G.dist a b) (hQ : Q.length = G.dist c d)
    (hzP : z ∈ P.support) (hzQ : z ∈ Q.support) :
    G.dist a d + G.dist c b ≤ G.dist a b + G.dist c d := by
  have h1 : G.dist a d ≤ G.dist a z + G.dist z d := hconn.dist_triangle
  have h2 : G.dist c b ≤ G.dist c z + G.dist z b := hconn.dist_triangle
  have hp := dist_add_eq_of_mem_support hconn hP hzP
  have hq := dist_add_eq_of_mem_support hconn hQ hzQ
  omega

private lemma dist_cutRight_le_cast (h : IsLabelledContour c N ℓ) {r r' : ℕ}
    (hrr : r ≤ r') :
    (((cutGraph c N ℓ).dist (cutRight c N r) (cutRight c N r') : ℕ) : ℤ) =
      (r' : ℤ) - r := by
  rw [h.dist_cutRight]
  rw [abs_of_nonpos (by omega : (r : ℤ) - r' ≤ 0)]
  omega

private lemma dist_cutLeft_le_cast (h : IsLabelledContour c N ℓ) {r r' : ℕ}
    (hrr : r ≤ r') :
    (((cutGraph c N ℓ).dist (cutLeft c N ℓ r) (cutLeft c N ℓ r') : ℕ) : ℤ) =
      (r' : ℤ) - r := by
  rw [h.dist_cutLeft]
  rw [abs_of_nonpos (by omega : (r : ℤ) - r' ≤ 0)]
  omega

private lemma dist_R_A_L_A_le (h : IsLabelledContour c N ℓ) {A U V : ℕ}
    (hAU : A ≤ U) (hAV : A ≤ V) :
    (((cutGraph c N ℓ).dist (cutRight c N A) (cutLeft c N ℓ A) : ℕ) : ℤ) ≤
      ((U : ℤ) - A) +
        (((cutGraph c N ℓ).dist (cutRight c N U) (cutLeft c N ℓ V) : ℕ) : ℤ) +
        ((V : ℤ) - A) := by
  have hconn := h.connected_cutGraph
  have h1 : (((cutGraph c N ℓ).dist (cutRight c N A) (cutLeft c N ℓ A) : ℕ) : ℤ) ≤
      (((cutGraph c N ℓ).dist (cutRight c N A) (cutRight c N U) : ℕ) : ℤ) +
        (((cutGraph c N ℓ).dist (cutRight c N U) (cutLeft c N ℓ A) : ℕ) : ℤ) := by
    exact_mod_cast hconn.dist_triangle
  have h2 : (((cutGraph c N ℓ).dist (cutRight c N U) (cutLeft c N ℓ A) : ℕ) : ℤ) ≤
      (((cutGraph c N ℓ).dist (cutRight c N U) (cutLeft c N ℓ V) : ℕ) : ℤ) +
        (((cutGraph c N ℓ).dist (cutLeft c N ℓ V) (cutLeft c N ℓ A) : ℕ) : ℤ) := by
    exact_mod_cast hconn.dist_triangle
  have hdr := dist_cutRight_le_cast h hAU
  have hdl : (((cutGraph c N ℓ).dist (cutLeft c N ℓ V) (cutLeft c N ℓ A) : ℕ) : ℤ) =
      (V : ℤ) - A := by
    rw [SimpleGraph.dist_comm]
    exact dist_cutLeft_le_cast h hAV
  linarith

/-- **A traversal bound extends to all indices, from the right boundary.** Suppose that
crossing the cut graph at the level `A` costs, up to `κ`, as much as going along the two
boundaries to the level `B ≥ A` and crossing there. Then going from a point of the right
boundary, of level at least `A`, to a point `J` of the left boundary between `A` and `B`
costs, up to `κ`, as much as going to the point `B` of the left boundary and then along this
boundary. -/
theorem IsLabelledContour.dist_cutLeft_add_le (h : IsLabelledContour c N ℓ)
    {A B J J' : ℕ} {κ : ℤ} (hAJ : A ≤ J) (hJB : J ≤ B) (hAJ' : A ≤ J')
    (hκ : ((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ B) : ℤ) + 2 * (B - A) ≤
      (cutGraph c N ℓ).dist (cutRight c N A) (cutLeft c N ℓ A) + κ) :
    ((cutGraph c N ℓ).dist (cutRight c N J') (cutLeft c N ℓ B) : ℤ) + (B - J) ≤
      (cutGraph c N ℓ).dist (cutRight c N J') (cutLeft c N ℓ J) + κ := by
  have hAB : A ≤ B := hAJ.trans hJB
  have hκ' := hκ
  by_cases hJ'B : J' ≤ B
  · have hA : (((cutGraph c N ℓ).dist (cutRight c N J') (cutLeft c N ℓ B) : ℕ) : ℤ) ≤
        ((B : ℤ) - J') +
          (((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ B) : ℕ) : ℤ) := by
      have htri : (((cutGraph c N ℓ).dist (cutRight c N J') (cutLeft c N ℓ B) : ℕ) : ℤ) ≤
          (((cutGraph c N ℓ).dist (cutRight c N J') (cutRight c N B) : ℕ) : ℤ) +
            (((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ B) : ℕ) : ℤ) := by
        exact_mod_cast h.connected_cutGraph.dist_triangle
      have hr := dist_cutRight_le_cast h hJ'B
      linarith
    have hB : (((cutGraph c N ℓ).dist (cutRight c N A) (cutLeft c N ℓ A) : ℕ) : ℤ) ≤
        ((J' : ℤ) - A) +
          (((cutGraph c N ℓ).dist (cutRight c N J') (cutLeft c N ℓ J) : ℕ) : ℤ) +
          ((J : ℤ) - A) := dist_R_A_L_A_le h hAJ' hAJ
    linarith
  · have hBJ' : B ≤ J' := le_of_not_ge hJ'B
    have hP := h.connected_cutGraph.exists_walk_length_eq_dist
      (cutRight c N J') (cutLeft c N ℓ J)
    obtain ⟨P, hP⟩ := hP
    have hQ := h.connected_cutGraph.exists_walk_length_eq_dist
      (cutRight c N B) (cutLeft c N ℓ B)
    obtain ⟨Q, hQ⟩ := hQ
    have hmeet := h.exists_mem_support (i := B) (j := J) (j' := J')
      (Or.inr ⟨hJB, hBJ'⟩) P Q
    obtain ⟨z, hzP, hzQ⟩ := hmeet
    have hcross_nat := dist_comm_add_le_of_geodesics h.connected_cutGraph hP hQ hzP hzQ
    have hcross : (((cutGraph c N ℓ).dist (cutRight c N J') (cutLeft c N ℓ B) : ℕ) : ℤ) +
        (((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ J) : ℕ) : ℤ) ≤
        (((cutGraph c N ℓ).dist (cutRight c N J') (cutLeft c N ℓ J) : ℕ) : ℤ) +
        (((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ B) : ℕ) : ℤ) := by
      exact_mod_cast hcross_nat
    have hB : (((cutGraph c N ℓ).dist (cutRight c N A) (cutLeft c N ℓ A) : ℕ) : ℤ) ≤
        ((B : ℤ) - A) +
          (((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ J) : ℕ) : ℤ) +
          ((J : ℤ) - A) := dist_R_A_L_A_le h hAB hAJ
    linarith

/-- **A traversal bound extends to all indices, from the left boundary.** The same with the
two boundaries exchanged. -/
theorem IsLabelledContour.dist_cutRight_add_le (h : IsLabelledContour c N ℓ)
    {A B J J' : ℕ} {κ : ℤ} (hAJ : A ≤ J) (hJB : J ≤ B) (hAJ' : A ≤ J')
    (hκ : ((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ B) : ℤ) + 2 * (B - A) ≤
      (cutGraph c N ℓ).dist (cutRight c N A) (cutLeft c N ℓ A) + κ) :
    ((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ J') : ℤ) + (B - J) ≤
      (cutGraph c N ℓ).dist (cutRight c N J) (cutLeft c N ℓ J') + κ := by
  have hAB : A ≤ B := hAJ.trans hJB
  by_cases hJ'B : J' ≤ B
  · have hA : (((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ J') : ℕ) : ℤ) ≤
        (((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ B) : ℕ) : ℤ) +
          ((B : ℤ) - J') := by
      have htri : (((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ J') : ℕ) : ℤ) ≤
          (((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ B) : ℕ) : ℤ) +
            (((cutGraph c N ℓ).dist (cutLeft c N ℓ B) (cutLeft c N ℓ J') : ℕ) : ℤ) := by
        exact_mod_cast h.connected_cutGraph.dist_triangle
      have hl : (((cutGraph c N ℓ).dist (cutLeft c N ℓ B) (cutLeft c N ℓ J') : ℕ) : ℤ) =
          (B : ℤ) - J' := by
        rw [SimpleGraph.dist_comm]
        exact dist_cutLeft_le_cast h hJ'B
      linarith
    have hB := dist_R_A_L_A_le h hAJ hAJ'
    linarith
  · have hBJ' : B ≤ J' := le_of_not_ge hJ'B
    have hP := h.connected_cutGraph.exists_walk_length_eq_dist
      (cutRight c N J) (cutLeft c N ℓ J')
    obtain ⟨P, hP⟩ := hP
    have hQ := h.connected_cutGraph.exists_walk_length_eq_dist
      (cutRight c N B) (cutLeft c N ℓ B)
    obtain ⟨Q, hQ⟩ := hQ
    have hmeet := h.exists_mem_support (i := B) (j := J') (j' := J)
      (Or.inl ⟨hJB, hBJ'⟩) P Q
    obtain ⟨z, hzP, hzQ⟩ := hmeet
    have hcross_nat := dist_comm_add_le_of_geodesics h.connected_cutGraph hP hQ hzP hzQ
    have hcross : (((cutGraph c N ℓ).dist (cutRight c N J) (cutLeft c N ℓ B) : ℕ) : ℤ) +
        (((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ J') : ℕ) : ℤ) ≤
        (((cutGraph c N ℓ).dist (cutRight c N J) (cutLeft c N ℓ J') : ℕ) : ℤ) +
        (((cutGraph c N ℓ).dist (cutRight c N B) (cutLeft c N ℓ B) : ℕ) : ℤ) := by
      exact_mod_cast hcross_nat
    have hB := dist_R_A_L_A_le h hAJ hAB
    linarith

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

private lemma firstHit_cutRight (h : IsLabelledContour c N ℓ) {p b : ℕ} (hpN : p ≤ N)
    (hgt : ∀ q, p ≤ q → q ≤ N → ℓ (c 0) - b < ℓ (c q)) :
    firstHit c N ℓ p (ℓ (c 0) - b) = N + b := by
  set S := firstHit c N ℓ p (ℓ (c 0) - b)
  have hmem := firstHit_mem h p (ℓ (c 0) - b)
  have hle : S ≤ N + b :=
    firstHit_min (p := p) (q := ℓ (c 0) - b) (k := N + b) (by omega)
      (by rw [h.cutLabelAt_add b])
  refine le_antisymm hle ?_
  by_contra hnot
  have hlt : S < N + b := lt_of_not_ge hnot
  have hSp : p ≤ S := hmem.1
  have hSle : cutLabelAt c N ℓ S ≤ ℓ (c 0) - b := hmem.2
  by_cases hSN : S ≤ N
  · have hgt' := hgt S hSp hSN
    rw [cutLabelAt_of_le c N ℓ hSN] at hSle
    omega
  · have hNS : N < S := lt_of_not_ge hSN
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hNS.le
    have hrlt : r < b := by omega
    rw [hr, h.cutLabelAt_add r] at hSle
    omega

private lemma firstHit_cutLeft (h : IsLabelledContour c N ℓ) {p b : ℕ} (hpN : p ≤ N)
    (hgt : ∀ q ≤ p, ℓ (c 0) - b < ℓ (c q)) :
    firstHit c N ℓ p (ℓ (c 0) - b) =
      sInf {k : ℕ | cutLabelAt c N ℓ k = ℓ (c 0) - b} := by
  set T := {k : ℕ | cutLabelAt c N ℓ k = ℓ (c 0) - b}
  have hTne : T.Nonempty := ⟨N + b, h.cutLabelAt_add b⟩
  have hTmem : cutLabelAt c N ℓ (sInf T) = ℓ (c 0) - b := Nat.sInf_mem hTne
  have hpsInf : p ≤ sInf T := by
    by_contra hnot
    have hle : sInf T ≤ p := le_of_not_ge hnot
    have hgt' := hgt (sInf T) hle
    have hleq : sInf T ≤ N := hle.trans hpN
    have hval : ℓ (c (sInf T)) = ℓ (c 0) - b := by
      rw [← cutLabelAt_of_le c N ℓ hleq]
      exact hTmem
    omega
  have hq : ℓ (c 0) - b ≤ cutLabelAt c N ℓ p := by
    rw [cutLabelAt_of_le c N ℓ hpN]
    have := hgt p le_rfl
    omega
  have hSlabel : cutLabelAt c N ℓ (firstHit c N ℓ p (ℓ (c 0) - b)) = ℓ (c 0) - b :=
    firstHit_label_eq h hq
  refine le_antisymm ?_ ?_
  · exact firstHit_min hpsInf (le_of_eq hTmem)
  · exact Nat.sInf_le (show firstHit c N ℓ p (ℓ (c 0) - b) ∈ T from hSlabel)

private lemma dist_cutVertex_cutRight_le (h : IsLabelledContour c N ℓ) {p b : ℕ} (hpN : p ≤ N)
    (hgt : ∀ q, p ≤ q → q ≤ N → ℓ (c 0) - b < ℓ (c q)) :
    (((cutGraph c N ℓ).dist (cutVertex c N p) (cutRight c N b) : ℕ) : ℤ) ≤
      cutLabelAt c N ℓ p - (ℓ (c 0) - b) := by
  have hq : ℓ (c 0) - b ≤ cutLabelAt c N ℓ p := by
    rw [cutLabelAt_of_le c N ℓ hpN]
    have := hgt p le_rfl hpN
    omega
  obtain ⟨w, hw⟩ := exists_walk_firstHit h (cutLabelAt c N ℓ p - (ℓ (c 0) - b)).toNat hq rfl
  have hS := firstHit_cutRight h hpN hgt
  have hSright : cutVertex c N (firstHit c N ℓ p (ℓ (c 0) - b)) = cutRight c N b := by
    rw [hS, cutRight]
  let w' := w.copy rfl hSright
  have hdist : (cutGraph c N ℓ).dist (cutVertex c N p) (cutRight c N b) ≤ w'.length :=
    SimpleGraph.dist_le w'
  have hdist_int : (((cutGraph c N ℓ).dist (cutVertex c N p) (cutRight c N b) : ℕ) : ℤ) ≤
      ((w'.length : ℕ) : ℤ) := by exact_mod_cast hdist
  rw [SimpleGraph.Walk.length_copy, hw] at hdist_int
  have hnonneg : 0 ≤ cutLabelAt c N ℓ p - (ℓ (c 0) - b) := by omega
  rw [Int.toNat_of_nonneg hnonneg] at hdist_int
  exact hdist_int

private lemma dist_cutVertex_cutLeft_le (h : IsLabelledContour c N ℓ) {p b : ℕ} (hpN : p ≤ N)
    (hgt : ∀ q ≤ p, ℓ (c 0) - b < ℓ (c q)) :
    (((cutGraph c N ℓ).dist (cutVertex c N p) (cutLeft c N ℓ b) : ℕ) : ℤ) ≤
      cutLabelAt c N ℓ p - (ℓ (c 0) - b) := by
  have hq : ℓ (c 0) - b ≤ cutLabelAt c N ℓ p := by
    rw [cutLabelAt_of_le c N ℓ hpN]
    have := hgt p le_rfl
    omega
  obtain ⟨w, hw⟩ := exists_walk_firstHit h (cutLabelAt c N ℓ p - (ℓ (c 0) - b)).toNat hq rfl
  have hS := firstHit_cutLeft h hpN hgt
  have hSleft : cutVertex c N (firstHit c N ℓ p (ℓ (c 0) - b)) = cutLeft c N ℓ b := by
    rw [hS, cutLeft]
  let w' := w.copy rfl hSleft
  have hdist : (cutGraph c N ℓ).dist (cutVertex c N p) (cutLeft c N ℓ b) ≤ w'.length :=
    SimpleGraph.dist_le w'
  have hdist_int : (((cutGraph c N ℓ).dist (cutVertex c N p) (cutLeft c N ℓ b) : ℕ) : ℤ) ≤
      ((w'.length : ℕ) : ℤ) := by exact_mod_cast hdist
  rw [SimpleGraph.Walk.length_copy, hw] at hdist_int
  have hnonneg : 0 ≤ cutLabelAt c N ℓ p - (ℓ (c 0) - b) := by omega
  rw [Int.toNat_of_nonneg hnonneg] at hdist_int
  exact hdist_int

/-- **Crossing through a vertex seen from both boundaries.** Let a geodesic between the points
`a` of the two boundaries visit a vertex `c p₁ = c p₂`, and let the labels be greater than
`ℓ (c 0) - b` before `p₁` and after `p₂`, `b ≤ a`. Then crossing at the level `a` costs as
much as going along the two boundaries to the level `b` and crossing there. -/
theorem IsLabelledContour.dist_add_le_of_mem_support (h : IsLabelledContour c N ℓ)
    {a b p₁ p₂ : ℕ} (hba : b ≤ a) (hp : p₁ ≤ p₂) (hp₂ : p₂ ≤ N) (hv : c p₁ = c p₂)
    (h₁ : ∀ p ≤ p₁, ℓ (c 0) - b < ℓ (c p))
    (h₂ : ∀ p, p₂ ≤ p → p ≤ N → ℓ (c 0) - b < ℓ (c p))
    (ω : (cutGraph c N ℓ).Walk (cutRight c N a) (cutLeft c N ℓ a))
    (hω : ω.length = (cutGraph c N ℓ).dist (cutRight c N a) (cutLeft c N ℓ a))
    (hmem : .inl (c p₁) ∈ ω.support) :
    (cutGraph c N ℓ).dist (cutRight c N b) (cutLeft c N ℓ b) + 2 * (a - b) ≤
      (cutGraph c N ℓ).dist (cutRight c N a) (cutLeft c N ℓ a) := by
  have hp₁N : p₁ ≤ N := hp.trans hp₂
  have hright := dist_cutVertex_cutRight_le h hp₂ h₂
  rw [cutVertex_of_le c N hp₂, ← hv] at hright
  rw [cutLabelAt_of_le c N ℓ hp₂, ← hv] at hright
  have hleft := dist_cutVertex_cutLeft_le h hp₁N h₁
  rw [cutVertex_of_le c N hp₁N] at hleft
  rw [cutLabelAt_of_le c N ℓ hp₁N] at hleft
  have hright_sym :
      (((cutGraph c N ℓ).dist (cutRight c N b) (.inl (c p₁)) : ℕ) : ℤ) ≤
        ℓ (c p₁) - (ℓ (c 0) - b) := by
    rw [SimpleGraph.dist_comm]
    exact hright
  have htri : (((cutGraph c N ℓ).dist (cutRight c N b) (cutLeft c N ℓ b) : ℕ) : ℤ) ≤
      (((cutGraph c N ℓ).dist (cutRight c N b) (.inl (c p₁)) : ℕ) : ℤ) +
        (((cutGraph c N ℓ).dist (.inl (c p₁)) (cutLeft c N ℓ b) : ℕ) : ℤ) := by
    exact_mod_cast h.connected_cutGraph.dist_triangle
  have hsplit : (cutGraph c N ℓ).dist (cutRight c N a) (.inl (c p₁)) +
      (cutGraph c N ℓ).dist (.inl (c p₁)) (cutLeft c N ℓ a) =
        (cutGraph c N ℓ).dist (cutRight c N a) (cutLeft c N ℓ a) :=
    dist_add_eq_of_mem_support h.connected_cutGraph hω hmem
  have hsplit_int :
      (((cutGraph c N ℓ).dist (cutRight c N a) (.inl (c p₁)) : ℕ) : ℤ) +
        (((cutGraph c N ℓ).dist (.inl (c p₁)) (cutLeft c N ℓ a) : ℕ) : ℤ) =
        (((cutGraph c N ℓ).dist (cutRight c N a) (cutLeft c N ℓ a) : ℕ) : ℤ) := by
    exact_mod_cast hsplit
  have hlabR : cutLabel c ℓ (cutRight c N a) = ℓ (c 0) - a := by
    simpa [cutRight, cutLabelAt] using h.cutLabelAt_add a
  have hlabL : cutLabel c ℓ (cutLeft c N ℓ a) = ℓ (c 0) - a := h.cutLabel_cutLeft a
  have hgtp : ℓ (c 0) - b < ℓ (c p₁) := h₁ p₁ le_rfl
  have hlowR : ℓ (c p₁) - (ℓ (c 0) - a) ≤
      (((cutGraph c N ℓ).dist (cutRight c N a) (.inl (c p₁)) : ℕ) : ℤ) := by
    have habs := h.abs_cutLabel_sub_le_dist (cutRight c N a) (.inl (c p₁))
    rw [hlabR, cutLabel_inl] at habs
    have hnonpos : ℓ (c 0) - (a : ℤ) - ℓ (c p₁) ≤ 0 := by omega
    rw [abs_of_nonpos hnonpos] at habs
    omega
  have hlowL : ℓ (c p₁) - (ℓ (c 0) - a) ≤
      (((cutGraph c N ℓ).dist (.inl (c p₁)) (cutLeft c N ℓ a) : ℕ) : ℤ) := by
    have habs := h.abs_cutLabel_sub_le_dist (.inl (c p₁)) (cutLeft c N ℓ a)
    rw [hlabL, cutLabel_inl] at habs
    have hnonneg : 0 ≤ ℓ (c p₁) - (ℓ (c 0) - (a : ℤ)) := by omega
    rw [abs_of_nonneg hnonneg] at habs
    exact habs
  have hgoal_int :
      (((cutGraph c N ℓ).dist (cutRight c N b) (cutLeft c N ℓ b) : ℕ) : ℤ) +
        2 * ((a : ℤ) - b) ≤
      (((cutGraph c N ℓ).dist (cutRight c N a) (cutLeft c N ℓ a) : ℕ) : ℤ) := by
    linarith
  have hgoal_cast :
      (((cutGraph c N ℓ).dist (cutRight c N b) (cutLeft c N ℓ b) : ℕ) : ℤ) +
        2 * ((a - b : ℕ) : ℤ) ≤
      (((cutGraph c N ℓ).dist (cutRight c N a) (cutLeft c N ℓ a) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hba]
    exact hgoal_int
  exact_mod_cast hgoal_cast

private lemma cutVertex_inl_iff_local {p : ℕ} {u : V} :
    cutVertex c N p = .inl u ↔ p ≤ N ∧ c p = u := by
  by_cases hp : p ≤ N
  · simp [cutVertex, hp]
  · simp [cutVertex, hp]

private lemma not_mem_block_interval {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (hf : IsContourBlock c N c' M a f) {x : V ⊕ ℕ}
    (hx : ∀ w', x ≠ .inl (f w')) {p : ℕ} (hpa : a ≤ p) (hpM : p ≤ a + M) :
    cutVertex c N p ≠ x := by
  intro hpx
  have hpN : p ≤ N := hpM.trans hf.add_le
  have hpad : a + (p - a) = p := by omega
  have hcp : c p = f (c' (p - a)) := by
    have hcp' : c (a + (p - a)) = f (c' (p - a)) := hf.apply_add (p - a) (by omega)
    rwa [hpad] at hcp'
  have hxeq : x = .inl (f (c' (p - a))) := by
    rw [← hpx, cutVertex_of_le c N hpN, hcp]
  exact hx (c' (p - a)) hxeq

private lemma block_inner_positions {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (hf : IsContourBlock c N c' M a f) {w : W} (hw : w ≠ c' 0) {p : ℕ}
    (hp : cutVertex c N p = .inl (f w)) : a < p ∧ p < a + M := by
  obtain ⟨hpN, hcp⟩ := cutVertex_inl_iff_local.1 hp
  exact hf.lt_of_apply_eq w p hw hpN hcp

/-- **The entry into a block is not above its root.** If a vertex of a block, other than its
root, is adjacent in the cut graph to a vertex which is not in the block, then its label is at
most that of the root of the block. -/
theorem IsContourBlock.le_of_adj {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (hf : IsContourBlock c N c' M a f) (h' : IsLabelledContour c' M (ℓ ∘ f))
    {w : W} {x : V ⊕ ℕ} (hx : ∀ w', x ≠ .inl (f w')) (hw : w ≠ c' 0)
    (hadj : (cutGraph c N ℓ).Adj x (.inl (f w))) : ℓ (f w) ≤ ℓ (f (c' 0)) := by
  obtain ⟨i, j, harc, hend⟩ := hadj
  have hij : i < j := harc.1
  rcases hend with ⟨hix, hjw⟩ | ⟨hiw, hjx⟩
  · have hj := block_inner_positions hf hw hjw
    have hj1 : a < j := hj.1
    have hj2 : j < a + M := hj.2
    have hia : i < a := by
      by_contra hnot
      have hai : a ≤ i := le_of_not_gt hnot
      exact not_mem_block_interval hf hx hai (hij.le.trans hj2.le) hix
    have hmono := harc.2.2 a hia.le hj1
    have hlab_i : cutLabelAt c N ℓ i = cutLabel c ℓ x := by
      rw [cutLabelAt, hix]
    have hlab_j : cutLabelAt c N ℓ j = ℓ (f w) := by
      rw [cutLabelAt, hjw, cutLabel_inl]
    have haN : a ≤ N := by have := hf.add_le; omega
    have ha0 : c a = f (c' 0) := by simpa using hf.apply_add 0 (by omega)
    have hlabela : cutLabelAt c N ℓ a = ℓ (f (c' 0)) := by
      rw [cutLabelAt_of_le c N ℓ haN, ha0]
    have harc_lab := harc.2.1
    omega
  · have hi := block_inner_positions hf hw hiw
    have hi1 : a < i := hi.1
    have hi2 : i < a + M := hi.2
    have hjM : a + M < j := by
      by_contra hnot
      have hjle : j ≤ a + M := le_of_not_gt hnot
      exact not_mem_block_interval hf hx (hi1.le.trans hij.le) hjle hjx
    have hmono := harc.2.2 (a + M) hi2.le hjM
    have hlab_i : cutLabelAt c N ℓ i = ℓ (f w) := by
      rw [cutLabelAt, hiw, cutLabel_inl]
    have hMroot : c (a + M) = f (c' 0) := by
      rw [hf.apply_add M le_rfl, h'.last]
    have hlabelM : cutLabelAt c N ℓ (a + M) = ℓ (f (c' 0)) := by
      rw [cutLabelAt_of_le c N ℓ hf.add_le, hMroot]
    omega

private lemma cutLabel_cutRight_of_contour {V : Type*} {c' : ℕ → V} {M : ℕ}
    {ℓ' : V → ℤ} (h' : IsLabelledContour c' M ℓ') (r : ℕ) :
    cutLabel c' ℓ' (cutRight c' M r) = ℓ' (c' 0) - r := by
  simpa [cutRight, cutLabelAt] using h'.cutLabelAt_add r

private lemma IsContourBlock.root_label_eq {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (hf : IsContourBlock c N c' M a f) : ℓ (f (c' 0)) = ℓ (c a) := by
  rw [← hf.apply_add 0 (Nat.zero_le M)]
  simp

/-- **Crossing many blocks is long.** Let a walk go from a vertex visited after some disjoint
blocks to a vertex visited before them, as in `IsContourBlock.exists_crossing`. If each
crossing of a block, between points of its boundaries with labels met by the walk, has length
at least `m`, then the length of the walk is at least `m` times the number of blocks. -/
theorem IsContourBlock.card_mul_le_length (h : IsLabelledContour c N ℓ) {ι : Type*} [Fintype ι]
    {W : ι → Type*} {c' : ∀ i, ℕ → W i} {M a : ι → ℕ} {f : ∀ i, W i → V}
    (hf : ∀ i, IsContourBlock c N (c' i) (M i) (a i) (f i))
    (h' : ∀ i, IsLabelledContour (c' i) (M i) (ℓ ∘ f i))
    (hdisj : ∀ i j, i ≠ j → a i + M i ≤ a j ∨ a j + M j ≤ a i)
    {x y : V ⊕ ℕ} (ω : (cutGraph c N ℓ).Walk x y)
    (hx : ∀ i, ∃ p, a i + M i < p ∧ cutVertex c N p = x)
    (hy : ∀ i, ∃ p < a i, cutVertex c N p = y)
    (hz : ∀ i p q, p ≤ a i → a i + M i ≤ q → cutVertex c N p = cutVertex c N q →
      cutVertex c N p ∉ ω.support)
    (hlow : ∀ i, ∀ p < a i, cutVertex c N p ∈ ω.support →
      ∃ k, a i ≤ k ∧ k ≤ a i + M i ∧ ℓ (c k) < ℓ (c p)) {m : ℕ}
    (hm : ∀ i, ∀ r r' : ℕ, 1 ≤ r → 1 ≤ r' →
      (∃ v ∈ ω.support, cutLabel c ℓ v = ℓ (c (a i)) - r) →
      (∃ v ∈ ω.support, cutLabel c ℓ v = ℓ (c (a i)) - r') →
      m ≤ (cutGraph (c' i) (M i) (ℓ ∘ f i)).dist (cutRight (c' i) (M i) r)
        (cutLeft (c' i) (M i) (ℓ ∘ f i) r')) :
    Fintype.card ι * m ≤ ω.length := by
  classical
  have hcross : ∀ i, ∃ t' t'' r r' : ℕ, 1 ≤ t' ∧ t' ≤ t'' ∧ t'' < ω.length ∧
      1 ≤ r ∧ 1 ≤ r' ∧
      (∀ s, t' ≤ s → s ≤ t'' → ∃ w, w ≠ (c' i) 0 ∧ ω.getVert s = .inl (f i w)) ∧
      ω.getVert (t' - 1) = blockMap c N ℓ (M i) (a i) (f i) (cutRight (c' i) (M i) r) ∧
      ω.getVert t'' = blockMap c N ℓ (M i) (a i) (f i)
        (cutLeft (c' i) (M i) (ℓ ∘ f i) r') ∧
      (cutGraph (c' i) (M i) (ℓ ∘ f i)).dist (cutRight (c' i) (M i) r)
        (cutLeft (c' i) (M i) (ℓ ∘ f i) r') ≤ t'' - t' + 1 := by
    intro i
    exact IsContourBlock.exists_crossing h (hf i) (h' i) ω (hx i) (hy i) (hz i) (hlow i)
  choose t' t'' r r' hs using hcross
  have ht'1 : ∀ i, 1 ≤ t' i := fun i => (hs i).1
  have ht'le : ∀ i, t' i ≤ t'' i := fun i => (hs i).2.1
  have ht''lt : ∀ i, t'' i < ω.length := fun i => (hs i).2.2.1
  have hinner : ∀ i s, t' i ≤ s → s ≤ t'' i →
      ∃ w, w ≠ (c' i) 0 ∧ ω.getVert s = .inl (f i w) := by
    intro i
    exact (hs i).2.2.2.2.2.1
  have hmle : ∀ i, m ≤ t'' i - t' i + 1 := by
    intro i
    rcases hs i with ⟨ht₁, ht₁le, -, hr₁, hr'₁, -, hentry, hexit, hdist⟩
    have hvm : ω.getVert (t' i - 1) ∈ ω.support := ω.getVert_mem_support _
    have hv'm : ω.getVert (t'' i) ∈ ω.support := ω.getVert_mem_support _
    have hvl : cutLabel c ℓ (ω.getVert (t' i - 1)) = ℓ (c (a i)) - r i := by
      rw [hentry, cutLabel_blockMap h (hf i) (h' i)]
      rw [cutLabel_cutRight_of_contour (h' i) (r i)]
      change ℓ (f i ((c' i) 0)) - (r i : ℤ) = ℓ (c (a i)) - (r i : ℤ)
      rw [IsContourBlock.root_label_eq (ℓ := ℓ) (hf i)]
    have hv'l : cutLabel c ℓ (ω.getVert (t'' i)) = ℓ (c (a i)) - r' i := by
      rw [hexit, cutLabel_blockMap h (hf i) (h' i)]
      rw [(h' i).cutLabel_cutLeft (r' i)]
      change ℓ (f i ((c' i) 0)) - (r' i : ℤ) = ℓ (c (a i)) - (r' i : ℤ)
      rw [IsContourBlock.root_label_eq (ℓ := ℓ) (hf i)]
    have hi := hm i (r i) (r' i) hr₁ hr'₁
      ⟨ω.getVert (t' i - 1), hvm, hvl⟩ ⟨ω.getVert (t'' i), hv'm, hv'l⟩
    omega
  let S : ι → Finset ℕ := fun i => Finset.Icc (t' i) (t'' i)
  have hdisjS : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro s hsi hsj
    rw [Finset.mem_Icc] at hsi hsj
    rcases hinner i s hsi.1 hsi.2 with ⟨wi, hwi, hvi⟩
    rcases hinner j s hsj.1 hsj.2 with ⟨wj, hwj, hvj⟩
    have heq : f i wi = f j wj := by
      exact Sum.inl.inj (hvi.symm.trans hvj)
    obtain ⟨p, hpN, hcp⟩ := h.exists_eq (f i wi)
    have hpi_vertex : cutVertex c N p = .inl (f i wi) := by
      rw [cutVertex_of_le c N hpN, hcp]
    have hpj_vertex : cutVertex c N p = .inl (f j wj) := by
      rw [cutVertex_of_le c N hpN, hcp, heq]
    have hpi := block_inner_positions (hf i) hwi hpi_vertex
    have hpj := block_inner_positions (hf j) hwj hpj_vertex
    have hpi1 : a i < p := hpi.1
    have hpi2 : p < a i + M i := hpi.2
    have hpj1 : a j < p := hpj.1
    have hpj2 : p < a j + M j := hpj.2
    rcases hdisj i j hij with hle | hle
    · omega
    · omega
  have hsub : (Finset.univ.biUnion S) ⊆ Finset.Icc 1 (ω.length - 1) := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨i, -, hsi⟩ := hs
    rw [Finset.mem_Icc] at hsi ⊢
    constructor
    · exact (ht'1 i).trans hsi.1
    · have := ht''lt i
      omega
  have hcard_union : (Finset.univ.biUnion S).card = ∑ i : ι, (S i).card := by
    simpa using Finset.card_biUnion (s := (Finset.univ : Finset ι)) (t := S) hdisjS
  have hsum_card : ∀ i, (S i).card = t'' i - t' i + 1 := by
    intro i
    rw [Nat.card_Icc]
    have := ht'le i
    omega
  calc
    Fintype.card ι * m = ∑ _ : ι, m := by
      simp [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i : ι, (t'' i - t' i + 1) := Finset.sum_le_sum (fun i _ => hmle i)
    _ = ∑ i : ι, (S i).card := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hsum_card i).symm
    _ = (Finset.univ.biUnion S).card := hcard_union.symm
    _ ≤ (Finset.Icc 1 (ω.length - 1)).card := Finset.card_le_card hsub
    _ ≤ ω.length := by
      rw [Nat.card_Icc]
      omega

end BrownianMap

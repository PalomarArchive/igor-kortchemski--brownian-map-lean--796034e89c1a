/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FirstHit
public import BrownianMap.Probability.SignSums
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Vector.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Oscillation of labels along ancestral lines

Bounds for partial sums of signs and for oscillations on the ancestral lines of increment trees.
-/

@[expose] public section

open scoped ENNReal
open scoped Classical

namespace BrownianMap

private def signSum {k : ℕ} (v : List.Vector SignType k) (j : ℕ) : ℤ :=
  (List.map (fun e => (e : ℤ)) (v.toList.take j)).sum

private def endSum {k : ℕ} (v : List.Vector SignType k) : ℤ :=
  (List.map (fun e => (e : ℤ)) v.toList).sum

private def Reaches (k : ℕ) (s c : ℤ) (v : List.Vector SignType k) : Prop :=
  ∃ j : ℕ, j ≤ k ∧ c ≤ s + signSum v j

private def Ends (k : ℕ) (s c : ℤ) (v : List.Vector SignType k) : Prop :=
  c ≤ s + endSum v

private def vectorConsEquiv (k : ℕ) :
    List.Vector SignType (k + 1) ≃ SignType × List.Vector SignType k where
  toFun v := (v.head, v.tail)
  invFun p := p.1 ::ᵥ p.2
  left_inv v := List.Vector.cons_head_tail v
  right_inv p := by simp

private theorem reaches_cons {k : ℕ} {s c : ℤ} (hs : s < c) (e : SignType)
    (v : List.Vector SignType k) :
    Reaches (k + 1) s c (e ::ᵥ v) ↔ Reaches k (s + (e : ℤ)) c v := by
  constructor
  · rintro ⟨j, hj, hsum⟩
    cases j with
    | zero =>
        simp [signSum] at hsum
        omega
    | succ j =>
        refine ⟨j, Nat.succ_le_succ_iff.mp hj, ?_⟩
        simpa [signSum, add_assoc] using hsum
  · rintro ⟨j, hj, hsum⟩
    refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
    simpa [signSum, add_assoc] using hsum

private theorem reaches_cons_iff {k : ℕ} {s c : ℤ} (hs : s < c)
    (v : List.Vector SignType (k + 1)) :
    Reaches (k + 1) s c v ↔ Reaches k (s + (v.head : ℤ)) c v.tail := by
  rw [← List.Vector.cons_head_tail v]
  simp only [List.Vector.head_cons, List.Vector.tail_cons]
  exact reaches_cons hs _ _

private def reachConsEquiv (k : ℕ) {s c : ℤ} (hs : s < c) :
    {v : List.Vector SignType (k + 1) // Reaches (k + 1) s c v} ≃
      Σ e : SignType, {v : List.Vector SignType k // Reaches k (s + (e : ℤ)) c v} :=
  (Equiv.subtypeEquiv (vectorConsEquiv k) (reaches_cons_iff hs)).trans
    (Equiv.subtypeProdEquivSigmaSubtype _)

private theorem ends_cons {k : ℕ} (s c : ℤ) (e : SignType) (v : List.Vector SignType k) :
    Ends (k + 1) s c (e ::ᵥ v) ↔ Ends k (s + (e : ℤ)) c v := by
  simp [Ends, endSum, add_assoc]

private def endConsEquiv (k : ℕ) (s c : ℤ) :
    {v : List.Vector SignType (k + 1) // Ends (k + 1) s c v} ≃
      Σ e : SignType, {v : List.Vector SignType k // Ends k (s + (e : ℤ)) c v} := by
  apply (Equiv.subtypeEquiv (vectorConsEquiv k) ?_).trans
    (Equiv.subtypeProdEquivSigmaSubtype _)
  intro v
  change Ends (k + 1) s c v ↔ Ends k (s + (v.head : ℤ)) c v.tail
  rw [← List.Vector.cons_head_tail v]
  simp only [List.Vector.head_cons, List.Vector.tail_cons]
  exact ends_cons _ _ _ _

private theorem card_reaches_succ (k : ℕ) {s c : ℤ} (hs : s < c) :
    Fintype.card {v : List.Vector SignType (k + 1) // Reaches (k + 1) s c v} =
      ∑ e : SignType,
        Fintype.card {v : List.Vector SignType k // Reaches k (s + (e : ℤ)) c v} :=
  (Fintype.card_congr (reachConsEquiv k hs)).trans Fintype.card_sigma

private theorem card_ends_succ (k : ℕ) (s c : ℤ) :
    Fintype.card {v : List.Vector SignType (k + 1) // Ends (k + 1) s c v} =
      ∑ e : SignType, Fintype.card {v : List.Vector SignType k // Ends k (s + (e : ℤ)) c v} :=
  (Fintype.card_congr (endConsEquiv k s c)).trans Fintype.card_sigma

private theorem signSum_ofFn {k : ℕ} (ε : Fin k → SignType) (j : ℕ) :
    signSum (List.Vector.ofFn ε) j = ∑ i : Fin k, if (i : ℕ) < j then (ε i : ℤ) else 0 := by
  induction k generalizing j with
  | zero => simp [signSum]
  | succ k ih =>
      cases j with
      | zero => simp [signSum]
      | succ j =>
          rw [Fin.sum_univ_succ]
          simpa [signSum] using ih (fun i => ε i.succ) j

private theorem endSum_ofFn {k : ℕ} (ε : Fin k → SignType) :
    endSum (List.Vector.ofFn ε) = ∑ i, (ε i : ℤ) := by
  induction k with
  | zero => simp [endSum]
  | succ k ih =>
      rw [Fin.sum_univ_succ]
      simpa [endSum] using ih (fun i => ε i.succ)

private theorem signSum_get {k : ℕ} (v : List.Vector SignType k) (j : ℕ) :
    signSum v j = ∑ i : Fin k, if (i : ℕ) < j then (v.get i : ℤ) else 0 := by
  rw [← List.Vector.ofFn_get v]
  simpa using signSum_ofFn v.get j

private theorem endSum_get {k : ℕ} (v : List.Vector SignType k) :
    endSum v = ∑ i, (v.get i : ℤ) := by
  rw [← List.Vector.ofFn_get v]
  simpa using endSum_ofFn v.get

private theorem card_reaches_le_of_le (k : ℕ) {s c : ℤ} (hcs : c ≤ s) :
    Fintype.card {v : List.Vector SignType k // Reaches k s c v} ≤
      2 * Fintype.card {v : List.Vector SignType k // Ends k s c v} := by
  classical
  let P : List.Vector SignType k → Prop := Ends k s c
  have hnot : Fintype.card {v : List.Vector SignType k // ¬P v} ≤
      Fintype.card {v : List.Vector SignType k // P v} := by
    let f : {v : List.Vector SignType k // ¬P v} →
        {v : List.Vector SignType k // P v} := fun v =>
      ⟨List.Vector.ofFn fun i => -v.1.get i, by
        have hv : s + endSum v.1 < c := lt_of_not_ge v.2
        have hneg : endSum v.1 < 0 := by omega
        change c ≤ s + endSum (List.Vector.ofFn fun i => -v.1.get i)
        rw [endSum_ofFn]
        rw [endSum_get] at hneg
        simp only [SignType.coe_neg, Finset.sum_neg_distrib]
        omega⟩
    apply Fintype.card_le_of_injective f
    intro x y hxy
    apply Subtype.ext
    ext i
    have h := congrArg (fun w : List.Vector SignType k => w.get i) (congrArg Subtype.val hxy)
    simpa [f] using h
  have htotal := Fintype.card_congr (Equiv.sumCompl P)
  simp only [Fintype.card_sum] at htotal
  have hreach := Fintype.card_subtype_le (Reaches k s c)
  change Fintype.card {v : List.Vector SignType k // Reaches k s c v} ≤
    2 * Fintype.card {v : List.Vector SignType k // P v}
  omega

private theorem card_reaches_le (k : ℕ) (s c : ℤ) :
    Fintype.card {v : List.Vector SignType k // Reaches k s c v} ≤
      2 * Fintype.card {v : List.Vector SignType k // Ends k s c v} := by
  induction k generalizing s with
  | zero =>
      by_cases hcs : c ≤ s
      · exact card_reaches_le_of_le 0 hcs
      · have hempty : IsEmpty {v : List.Vector SignType 0 // Reaches 0 s c v} := by
          constructor
          rintro ⟨v, j, hj, hsum⟩
          have hv : v = .nil := Subsingleton.elim _ _
          subst v
          simp [signSum] at hsum
          omega
        have hcard : Fintype.card {v : List.Vector SignType 0 // Reaches 0 s c v} = 0 := by
          rw [Fintype.card_eq_zero]
        omega
  | succ k ih =>
      by_cases hcs : c ≤ s
      · exact card_reaches_le_of_le (k + 1) hcs
      · have hs : s < c := lt_of_not_ge hcs
        rw [card_reaches_succ k hs, card_ends_succ k s c]
        calc
          ∑ e : SignType,
            Fintype.card {v : List.Vector SignType k // Reaches k (s + (e : ℤ)) c v} ≤
              ∑ e : SignType, 2 * Fintype.card {v : List.Vector SignType k //
                Ends k (s + (e : ℤ)) c v} :=
            Finset.sum_le_sum fun e _ => ih (s + (e : ℤ))
          _ = 2 * ∑ e : SignType, Fintype.card {v : List.Vector SignType k //
                Ends k (s + (e : ℤ)) c v} := by rw [Finset.mul_sum]

/-- **Maximal inequality** for sums of signs: the partial sums reach `c` for at most twice as many
sequences as the last one. -/
theorem card_exists_le_sum_signType_le (k : ℕ) (c : ℤ) :
    Nat.card {ε : Fin k → SignType // ∃ j : ℕ, j ≤ k ∧
      c ≤ ∑ i : Fin k, if (i : ℕ) < j then (ε i : ℤ) else 0} ≤
      2 * Nat.card {ε : Fin k → SignType // c ≤ ∑ i, (ε i : ℤ)} := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let e : List.Vector SignType k ≃ (Fin k → SignType) := Equiv.vectorEquivFin SignType k
  have hR := Fintype.card_congr
    (Equiv.subtypeEquiv e (p := Reaches k 0 c) (q := fun ε =>
      ∃ j : ℕ, j ≤ k ∧ c ≤ ∑ i : Fin k, if (i : ℕ) < j then (ε i : ℤ) else 0) (by
        intro v
        change Reaches k 0 c v ↔ ∃ j : ℕ, j ≤ k ∧
          c ≤ ∑ i : Fin k, if (i : ℕ) < j then (v.get i : ℤ) else 0
        simp only [Reaches, signSum_get, zero_add]))
  have hE := Fintype.card_congr
    (Equiv.subtypeEquiv e (p := Ends k 0 c) (q := fun ε => c ≤ ∑ i, (ε i : ℤ)) (by
        intro v
        change Ends k 0 c v ↔ c ≤ ∑ i, (v.get i : ℤ)
        simp only [Ends, endSum_get, zero_add]))
  rw [← hR, ← hE]
  exact card_reaches_le k 0 c

namespace IncrementTree

private def Fibre (T : IncrementTree) :=
  {u : List SpineStep × IncrementTree // assemble u.1 u.2 = T}

private theorem join_eq_node_iff (P Q : IncrementTree) (ε : SignType) (t s : IncrementTree) :
    join P Q = .node ε t s ↔
      (P = .nil ∧ Q = .node ε t s) ∨ ∃ v, P = .node ε t v ∧ join v Q = s := by
  cases P with
  | nil => simp [join]
  | node δ u v =>
      simp only [join, BinaryTree.node.injEq]
      constructor
      · rintro ⟨rfl, rfl, h⟩
        exact Or.inr ⟨v, ⟨rfl, rfl, rfl⟩, h⟩
      · rintro (⟨h, _⟩ | ⟨w, h, hw⟩)
        · contradiction
        · rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, rfl, hw⟩

private def emptyFibre (T : IncrementTree) : Fibre T := ⟨([], T), rfl⟩

private theorem eq_emptyFibre {T : IncrementTree} {q : Fibre T} (hq : q.1.1 = []) :
    q = emptyFibre T := by
  rcases q with ⟨⟨l, R⟩, h⟩
  cases l with
  | nil => cases h; rfl
  | cons a l => contradiction

private theorem list_eq_nil_of_assemble_eq_nil {l : List SpineStep} {R : IncrementTree}
    (h : assemble l R = .nil) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l =>
      rcases a with ⟨P, δ, Q⟩
      cases P <;> simp [assemble, join] at h

private def fibreNilEquiv : Fibre .nil ≃ Unit where
  toFun _ := Unit.unit
  invFun _ := emptyFibre .nil
  left_inv q := (eq_emptyFibre (list_eq_nil_of_assemble_eq_nil q.2)).symm
  right_inv _ := rfl

private def fibreNodeDecomp (ε : SignType) (t s : IncrementTree) :
    Fibre (.node ε t s) → Unit ⊕ Fibre t ⊕ {q : Fibre s // q.1.1 ≠ []} := by
  rintro ⟨⟨l, R⟩, h⟩
  cases l with
  | nil => exact Sum.inl Unit.unit
  | cons a l =>
      rcases a with ⟨P, δ, Q⟩
      cases P with
      | nil =>
          change join .nil (.node δ (assemble l R) Q) = .node ε t s at h
          simp only [join, BinaryTree.node.injEq] at h
          rcases h with ⟨rfl, ht, rfl⟩
          exact Sum.inr (Sum.inl ⟨(l, R), ht⟩)
      | node η u v =>
          change join (.node η u v) (.node δ (assemble l R) Q) = .node ε t s at h
          simp only [join, BinaryTree.node.injEq] at h
          rcases h with ⟨rfl, rfl, hjoin⟩
          exact Sum.inr (Sum.inr ⟨⟨(⟨v, δ, Q⟩ :: l, R), hjoin⟩, by simp⟩)

private def fibreNodeAssemble (ε : SignType) (t s : IncrementTree) :
    Unit ⊕ Fibre t ⊕ {q : Fibre s // q.1.1 ≠ []} → Fibre (.node ε t s)
  | Sum.inl _ => emptyFibre (.node ε t s)
  | Sum.inr (Sum.inl q) =>
      ⟨(⟨BinaryTree.nil, ε, s⟩ :: q.1.1, q.1.2), by
        change join .nil (.node ε (assemble q.1.1 q.1.2) s) = .node ε t s
        simp only [join]
        rw [q.2]⟩
  | Sum.inr (Sum.inr ⟨q, hq⟩) => by
      rcases q with ⟨⟨l, R⟩, h⟩
      cases l with
      | nil => contradiction
      | cons a l =>
          exact ⟨(⟨BinaryTree.node ε t a.before, a.incr, a.after⟩ :: l, R), by
            change BinaryTree.node ε t (join a.before (.node a.incr (assemble l R) a.after)) =
              BinaryTree.node ε t s
            rw [show join a.before (.node a.incr (assemble l R) a.after) = s from h]⟩

private def fibreNodeEquiv (ε : SignType) (t s : IncrementTree) :
    Fibre (.node ε t s) ≃ Unit ⊕ Fibre t ⊕ {q : Fibre s // q.1.1 ≠ []} where
  toFun := fibreNodeDecomp ε t s
  invFun := fibreNodeAssemble ε t s
  left_inv := by
    rintro ⟨⟨l, R⟩, h⟩
    cases l with
    | nil => cases h; rfl
    | cons a l =>
        rcases a with ⟨P, δ, Q⟩
        cases P with
        | nil =>
            change join .nil (.node δ (assemble l R) Q) = .node ε t s at h
            simp only [join, BinaryTree.node.injEq] at h
            rcases h with ⟨rfl, ht, rfl⟩
            rfl
        | node η u v =>
            change join (.node η u v) (.node δ (assemble l R) Q) = .node ε t s at h
            simp only [join, BinaryTree.node.injEq] at h
            rcases h with ⟨rfl, rfl, hjoin⟩
            rfl
  right_inv := by
    intro z
    rcases z with z | z
    · rfl
    · rcases z with q | q
      · rcases q with ⟨⟨l, R⟩, h⟩
        rfl
      · rcases q with ⟨⟨⟨l, R⟩, h⟩, hq⟩
        cases l with
        | nil => contradiction
        | cons a l => rfl

private theorem finite_fibre (T : IncrementTree) : Finite (Fibre T) := by
  induction T with
  | nil => exact Finite.of_equiv Unit fibreNilEquiv.symm
  | node ε t s iht ihs =>
      let _ := iht
      let _ := ihs
      exact Finite.of_equiv _ (fibreNodeEquiv ε t s).symm

private theorem natCard_emptyLine_fibre (T : IncrementTree) :
    Nat.card {q : Fibre T // q.1.1 = []} = 1 := by
  let _ : Subsingleton {q : Fibre T // q.1.1 = []} := by
    constructor
    intro q r
    exact Subtype.ext ((eq_emptyFibre q.2).trans (eq_emptyFibre r.2).symm)
  let _ : Nonempty {q : Fibre T // q.1.1 = []} := ⟨⟨emptyFibre T, rfl⟩⟩
  exact Nat.card_unique

private theorem natCard_nonempty_fibre (T : IncrementTree) [Finite (Fibre T)] :
    Nat.card {q : Fibre T // q.1.1 ≠ []} = Nat.card (Fibre T) - 1 := by
  classical
  let _ := Fintype.ofFinite (Fibre T)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, natCard_emptyLine_fibre]

private theorem natCard_fibre (T : IncrementTree) : Nat.card (Fibre T) = T.numNodes + 1 := by
  let _ := finite_fibre T
  induction T with
  | nil =>
      rw [Nat.card_congr fibreNilEquiv]
      simp
  | node ε t s iht ihs =>
      let _ := finite_fibre t
      let _ := finite_fibre s
      rw [Nat.card_congr (fibreNodeEquiv ε t s), Nat.card_sum, Nat.card_sum, iht,
        natCard_nonempty_fibre, ihs]
      simp only [Nat.card_unique, BinaryTree.numNodes]
      omega

/-- A tree with `n` edges has `n + 1` vertices, each with one ancestral line. -/
theorem tsum_assemble_eq (F : IncrementTree → ℝ≥0∞) :
    ∑' u : List SpineStep × IncrementTree, F (assemble u.1 u.2) =
      ∑' T : IncrementTree, ((T.numNodes + 1 : ℕ) : ℝ≥0∞) * F T := by
  rw [← ENNReal.tsum_fiberwise (fun u : List SpineStep × IncrementTree => F (assemble u.1 u.2))
    (fun u => assemble u.1 u.2)]
  apply tsum_congr
  intro T
  let _ := finite_fibre T
  have hconst : (∑' q : (fun u : List SpineStep × IncrementTree => assemble u.1 u.2) ⁻¹' {T},
      F (assemble q.1.1 q.1.2)) = ∑' _ : Fibre T, F T := by
    apply tsum_congr
    intro q
    rw [show assemble q.1.1 q.1.2 = T from q.2]
  rw [hconst, ENNReal.tsum_const, ENat.card_eq_coe_natCard, natCard_fibre]
  rfl

private def stepSkeleton (a : SpineStep) : IncrementTree × IncrementTree := (a.before, a.after)

private def vectorSkeleton {q : ℕ} (v : List.Vector SpineStep q) :
    List.Vector (IncrementTree × IncrementTree) q := v.map stepSkeleton

private def vectorIncrements {q : ℕ} (v : List.Vector SpineStep q) : Fin q → SignType :=
  fun i => (v.get i).incr

private def spineOfSkeleton {q : ℕ} (sk : List.Vector (IncrementTree × IncrementTree) q)
    (ε : Fin q → SignType) : List.Vector SpineStep q :=
  List.Vector.ofFn fun i => ⟨sk.get i |>.1, ε i, sk.get i |>.2⟩

private def spineVectorEquiv (q : ℕ) :
    List.Vector SpineStep q ≃
      List.Vector (IncrementTree × IncrementTree) q × (Fin q → SignType) where
  toFun v := (vectorSkeleton v, vectorIncrements v)
  invFun z := spineOfSkeleton z.1 z.2
  left_inv v := by
    change spineOfSkeleton (vectorSkeleton v) (vectorIncrements v) = v
    ext i
    rcases hvi : v.get i with ⟨b, e, a⟩
    simp [hvi, spineOfSkeleton, vectorSkeleton, vectorIncrements, stepSkeleton]
  right_inv z := by
    apply Prod.ext
    · apply List.Vector.ext
      intro i
      change (List.Vector.map stepSkeleton (spineOfSkeleton z.1 z.2)).get i = z.1.get i
      rw [List.Vector.get_map]
      simp [spineOfSkeleton, stepSkeleton]
    · change vectorIncrements (spineOfSkeleton z.1 z.2) = z.2
      funext i
      simp [spineOfSkeleton, vectorIncrements]

private theorem skeleton_spineOfSkeleton {q : ℕ}
    (sk : List.Vector (IncrementTree × IncrementTree) q) (ε : Fin q → SignType) :
    vectorSkeleton (spineOfSkeleton sk ε) = sk := by
  apply List.Vector.ext
  intro i
  change (List.Vector.map stepSkeleton (spineOfSkeleton sk ε)).get i = sk.get i
  rw [List.Vector.get_map]
  simp [spineOfSkeleton, stepSkeleton]

private theorem numNodes_assemble_congr {l l' : List SpineStep}
    (h : List.map stepSkeleton l = List.map stepSkeleton l') (R : IncrementTree) :
    (assemble l R).numNodes = (assemble l' R).numNodes := by
  induction l generalizing l' with
  | nil =>
      cases l' with
      | nil => rfl
      | cons a' l' => contradiction
  | cons a l ih =>
      cases l' with
      | nil => contradiction
      | cons a' l' =>
          simp only [List.map_cons, List.cons.injEq] at h
          rcases h with ⟨ha, hl⟩
          have hb : a.before = a'.before := congrArg Prod.fst ha
          have haft : a.after = a'.after := congrArg Prod.snd ha
          dsimp only [assemble]
          rw [numNodes_join, numNodes_join]
          simp only [BinaryTree.numNodes]
          rw [hb, haft, ih hl]

private theorem numNodes_assemble_spineOfSkeleton {q : ℕ}
    (sk : List.Vector (IncrementTree × IncrementTree) q) (ε η : Fin q → SignType)
    (R : IncrementTree) :
    (assemble (spineOfSkeleton sk ε).toList R).numNodes =
      (assemble (spineOfSkeleton sk η).toList R).numNodes := by
  apply numNodes_assemble_congr
  have hε := congrArg (fun v : List.Vector (IncrementTree × IncrementTree) q => v.toList)
    (skeleton_spineOfSkeleton sk ε)
  have hη := congrArg (fun v : List.Vector (IncrementTree × IncrementTree) q => v.toList)
    (skeleton_spineOfSkeleton sk η)
  simpa only [vectorSkeleton, List.Vector.toList_map] using hε.trans hη.symm

private theorem weight_assemble_spineOfSkeleton {q : ℕ}
    (sk : List.Vector (IncrementTree × IncrementTree) q) (ε η : Fin q → SignType)
    (R : IncrementTree) :
    (assemble (spineOfSkeleton sk ε).toList R).weight =
      (assemble (spineOfSkeleton sk η).toList R).weight := by
  simp only [weight, numNodes_assemble_spineOfSkeleton sk ε η R]

private theorem sum_ite_one_eq_natCard {ι : Type*} [Fintype ι] (B : ι → Prop) :
    (∑ i, if B i then (1 : ℝ≥0∞) else 0) = Nat.card {i // B i} := by
  classical
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem natCard_signs (q : ℕ) : Nat.card (Fin q → SignType) = 3 ^ q := by
  rw [Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

private noncomputable def badSpineSum (q n : ℕ)
    (B : (Fin q → SignType) → Prop) : ℝ≥0∞ :=
  ∑' v : List.Vector SpineStep q, ∑' R : IncrementTree,
    if (assemble v.toList R).numNodes = n ∧ B (vectorIncrements v) then
      (assemble v.toList R).weight else 0

private noncomputable def baseSpineSum (q n : ℕ) : ℝ≥0∞ :=
  ∑' sk : List.Vector (IncrementTree × IncrementTree) q, ∑' R : IncrementTree,
    if (assemble (spineOfSkeleton sk (fun _ => 0)).toList R).numNodes = n then
      (assemble (spineOfSkeleton sk (fun _ => 0)).toList R).weight else 0

private theorem badSpineSum_eq (q n : ℕ) (B : (Fin q → SignType) → Prop) :
    badSpineSum q n B = (Nat.card {ε // B ε} : ℝ≥0∞) * baseSpineSum q n := by
  classical
  let e := spineVectorEquiv q
  have hpoint (sk : List.Vector (IncrementTree × IncrementTree) q) (ε : Fin q → SignType)
      (R : IncrementTree) :
      (if (assemble (e.symm (sk, ε)).toList R).numNodes = n ∧ B ε then
          (assemble (e.symm (sk, ε)).toList R).weight else 0) =
        if (assemble (spineOfSkeleton sk (fun _ => 0)).toList R).numNodes = n ∧ B ε then
          (assemble (spineOfSkeleton sk (fun _ => 0)).toList R).weight else 0 := by
    have hn := numNodes_assemble_spineOfSkeleton sk ε (fun _ => 0) R
    have hw := weight_assemble_spineOfSkeleton sk ε (fun _ => 0) R
    change (if (assemble (spineOfSkeleton sk ε).toList R).numNodes = n ∧ B ε then
        (assemble (spineOfSkeleton sk ε).toList R).weight else 0) = _
    rw [hn, hw]
  calc
    badSpineSum q n B = ∑' z : List.Vector (IncrementTree × IncrementTree) q ×
        (Fin q → SignType), ∑' R : IncrementTree,
          if (assemble (e.symm z).toList R).numNodes = n ∧ B z.2 then
            (assemble (e.symm z).toList R).weight else 0 := by
      rw [← e.tsum_eq]
      dsimp [e]
      simp only [Equiv.symm_apply_apply]
      rfl
    _ = ∑' sk : List.Vector (IncrementTree × IncrementTree) q, ∑' ε : Fin q → SignType,
        ∑' R : IncrementTree,
          if (assemble (e.symm (sk, ε)).toList R).numNodes = n ∧ B ε then
            (assemble (e.symm (sk, ε)).toList R).weight else 0 := ENNReal.tsum_prod'
    _ = ∑' sk : List.Vector (IncrementTree × IncrementTree) q, ∑' ε : Fin q → SignType,
        ∑' R : IncrementTree,
          if (assemble (spineOfSkeleton sk (fun _ => 0)).toList R).numNodes = n ∧ B ε then
            (assemble (spineOfSkeleton sk (fun _ => 0)).toList R).weight else 0 := by
      apply tsum_congr
      intro sk
      apply tsum_congr
      intro ε
      apply tsum_congr
      intro R
      exact hpoint sk ε R
    _ = ∑' sk : List.Vector (IncrementTree × IncrementTree) q,
        (Nat.card {ε // B ε} : ℝ≥0∞) * ∑' R : IncrementTree,
          if (assemble (spineOfSkeleton sk (fun _ => 0)).toList R).numNodes = n then
            (assemble (spineOfSkeleton sk (fun _ => 0)).toList R).weight else 0 := by
      apply tsum_congr
      intro sk
      rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro R
      rw [tsum_fintype]
      by_cases hN : (assemble (spineOfSkeleton sk (fun _ => 0)).toList R).numNodes = n
      · simp only [hN, true_and]
        simp only [ite_true]
        rw [← sum_ite_one_eq_natCard B, mul_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ε _
        by_cases hB : B ε <;> simp [hB]
      · simp [hN]
    _ = (Nat.card {ε // B ε} : ℝ≥0∞) * baseSpineSum q n := by
      rw [baseSpineSum, ← ENNReal.tsum_mul_left]

private theorem allSpineSum_eq (q n : ℕ) :
    badSpineSum q n (fun _ => True) = 3 ^ q * baseSpineSum q n := by
  have hcard : Nat.card {ε : Fin q → SignType // True} = 3 ^ q := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => True.intro), natCard_signs]
  rw [badSpineSum_eq, hcard]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem badSpineSum_le {q n : ℕ} {B : (Fin q → SignType) → Prop} {D : ℝ≥0∞}
    (h : (Nat.card {ε // B ε} : ℝ≥0∞) ≤ D * 3 ^ q) :
    badSpineSum q n B ≤ D * badSpineSum q n (fun _ => True) := by
  rw [badSpineSum_eq, allSpineSum_eq]
  calc
    (Nat.card {ε // B ε} : ℝ≥0∞) * baseSpineSum q n ≤ (D * 3 ^ q) * baseSpineSum q n :=
      mul_le_mul_left h _
    _ = D * (3 ^ q * baseSpineSum q n) := mul_assoc _ _ _

private def listSigmaEquiv (α : Type*) : List α ≃ Σ q : ℕ, List.Vector α q where
  toFun l := ⟨l.length, ⟨l, rfl⟩⟩
  invFun q := q.2.toList
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨q, ⟨l, rfl⟩⟩
    rfl

private theorem tsum_list_spine_eq (G : List SpineStep × IncrementTree → ℝ≥0∞) :
    ∑' u : List SpineStep × IncrementTree, G u =
      ∑' q : ℕ, ∑' v : List.Vector SpineStep q, ∑' R : IncrementTree, G (v.toList, R) := by
  rw [ENNReal.tsum_prod']
  calc
    ∑' l : List SpineStep, ∑' R : IncrementTree, G (l, R) =
        ∑' z : Σ q : ℕ, List.Vector SpineStep q,
          ∑' R : IncrementTree, G (z.2.toList, R) := by
      rw [← (listSigmaEquiv SpineStep).tsum_eq]
      rfl
    _ = ∑' q : ℕ, ∑' v : List.Vector SpineStep q, ∑' R : IncrementTree, G (v.toList, R) :=
      ENNReal.tsum_sigma (fun (_ : ℕ) (v : List.Vector SpineStep _) =>
        ∑' R : IncrementTree, G (v.toList, R))

private def finPrefix {r : ℕ} (ε : Fin r → SignType) (j : ℕ) : ℤ :=
  ∑ i : Fin r, if (i : ℕ) < j then (ε i : ℤ) else 0

private def negSigns {r : ℕ} (ε : Fin r → SignType) : Fin r → SignType := fun i => -ε i

private theorem finPrefix_neg {r : ℕ} (ε : Fin r → SignType) (j : ℕ) :
    finPrefix (negSigns ε) j = -finPrefix ε j := by
  simp only [finPrefix, negSigns, SignType.coe_neg, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (i : ℕ) < j <;> simp [hi]

private def PosReach (r : ℕ) (d : ℤ) (ε : Fin r → SignType) : Prop :=
  ∃ j : ℕ, j ≤ r ∧ d ≤ finPrefix ε j

private def AbsReach (r : ℕ) (d : ℤ) (ε : Fin r → SignType) : Prop :=
  ∃ j : ℕ, j ≤ r ∧ d ≤ |finPrefix ε j|

private def EndAbove (r : ℕ) (d : ℤ) (ε : Fin r → SignType) : Prop :=
  d ≤ ∑ i, (ε i : ℤ)

private def negSigns_equiv (r : ℕ) : (Fin r → SignType) ≃ (Fin r → SignType) where
  toFun := negSigns
  invFun := negSigns
  left_inv ε := by funext i; simp [negSigns]
  right_inv ε := by funext i; simp [negSigns]

private theorem absReach_iff (r : ℕ) (d : ℤ) (ε : Fin r → SignType) :
    AbsReach r d ε ↔ PosReach r d ε ∨ PosReach r d (negSigns ε) := by
  simp only [AbsReach, PosReach, finPrefix_neg]
  constructor
  · rintro ⟨j, hj, h⟩
    rcases le_abs.1 h with hp | hn
    · exact Or.inl ⟨j, hj, hp⟩
    · exact Or.inr ⟨j, hj, hn⟩
  · rintro (⟨j, hj, hp⟩ | ⟨j, hj, hn⟩)
    · exact ⟨j, hj, le_abs.2 (Or.inl hp)⟩
    · exact ⟨j, hj, le_abs.2 (Or.inr hn)⟩

private theorem card_posReach_neg (r : ℕ) (d : ℤ) :
    Nat.card {ε : Fin r → SignType // PosReach r d (negSigns ε)} =
      Nat.card {ε : Fin r → SignType // PosReach r d ε} := by
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (negSigns_equiv r)
  intro ε
  change PosReach r d ε ↔ PosReach r d (negSigns (negSigns ε))
  rw [show negSigns (negSigns ε) = ε from (negSigns_equiv r).left_inv ε]

private theorem card_absReach_le (r : ℕ) (d : ℤ) :
    Nat.card {ε : Fin r → SignType // AbsReach r d ε} ≤
      4 * Nat.card {ε : Fin r → SignType // EndAbove r d ε} := by
  classical
  have hOr : Nat.card {ε : Fin r → SignType // AbsReach r d ε} ≤
      Nat.card {ε : Fin r → SignType // PosReach r d ε} +
        Nat.card {ε : Fin r → SignType // PosReach r d (negSigns ε)} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    calc
      Fintype.card {ε : Fin r → SignType // AbsReach r d ε} =
          Fintype.card {ε : Fin r → SignType //
            PosReach r d ε ∨ PosReach r d (negSigns ε)} :=
        Fintype.card_congr (Equiv.subtypeEquivRight (absReach_iff r d))
      _ ≤ _ := Fintype.card_subtype_or _ _
  have hmax : Nat.card {ε : Fin r → SignType // PosReach r d ε} ≤
      2 * Nat.card {ε : Fin r → SignType // EndAbove r d ε} :=
    card_exists_le_sum_signType_le r d
  have hneg := card_posReach_neg r d
  omega

private theorem sum_ite_one_eq_natCard_real {ι : Type*} [Fintype ι] (B : ι → Prop) :
    (∑ i, if B i then (1 : ℝ) else 0) = Nat.card {i // B i} := by
  classical
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem finPrefix_cast {r : ℕ} (ε : Fin r → SignType) (j : ℕ) :
    (finPrefix ε j : ℝ) = ∑ i : Fin r, if (i : ℕ) < j then (ε i : ℝ) else 0 := by
  simp [finPrefix]

private theorem card_end_mul_pow_le (p r : ℕ) {d : ℤ} (hd : 1 ≤ d) {K : ℝ}
    (hK : ∀ r : ℕ, ∑ ε : Fin r → SignType,
      (∑ i : Fin r, (ε i : ℝ)) ^ (2 * p) ≤ K * (r : ℝ) ^ p * 3 ^ r) :
    (Nat.card {ε : Fin r → SignType // EndAbove r d ε} : ℝ) * (d : ℝ) ^ (2 * p) ≤
      K * (r : ℝ) ^ p * 3 ^ r := by
  classical
  have hmoment := hK r
  have hterm (ε : Fin r → SignType) :
      (if EndAbove r d ε then (d : ℝ) ^ (2 * p) else 0) ≤
        (∑ i : Fin r, (ε i : ℝ)) ^ (2 * p) := by
    by_cases hε : EndAbove r d ε
    · simp only [hε, ite_true]
      have hdR : 0 ≤ (d : ℝ) := by exact_mod_cast (by omega : 0 ≤ d)
      apply pow_le_pow_left₀ hdR
      change d ≤ ∑ i, (ε i : ℤ) at hε
      have hR := (Int.cast_le (R := ℝ)).2 hε
      simpa only [Int.cast_sum, SignType.intCast_cast] using hR
    · simp only [hε, ite_false]
      exact Even.pow_nonneg (even_two_mul p) _
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ε _ => hterm ε
  have hconst :
      (∑ ε : Fin r → SignType, if EndAbove r d ε then (d : ℝ) ^ (2 * p) else 0) =
        (Nat.card {ε : Fin r → SignType // EndAbove r d ε} : ℝ) * (d : ℝ) ^ (2 * p) := by
    rw [← sum_ite_one_eq_natCard_real (EndAbove r d), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ε _
    by_cases hε : EndAbove r d ε <;> simp [hε]
  rw [hconst] at hsum
  exact hsum.trans hmoment

private theorem card_absReach_mul_pow_le (p r : ℕ) {d : ℤ} (hd : 1 ≤ d) {K : ℝ}
    (hK : ∀ r : ℕ, ∑ ε : Fin r → SignType,
      (∑ i : Fin r, (ε i : ℝ)) ^ (2 * p) ≤ K * (r : ℝ) ^ p * 3 ^ r) :
    (Nat.card {ε : Fin r → SignType // AbsReach r d ε} : ℝ) * (d : ℝ) ^ (2 * p) ≤
      4 * K * (r : ℝ) ^ p * 3 ^ r := by
  have hc := card_absReach_le r d
  have he := card_end_mul_pow_le p r hd hK
  have hcR : (Nat.card {ε : Fin r → SignType // AbsReach r d ε} : ℝ) ≤
      4 * Nat.card {ε : Fin r → SignType // EndAbove r d ε} := by
    exact_mod_cast hc
  have hdR : 0 ≤ (d : ℝ) := by exact_mod_cast (by omega : 0 ≤ d)
  have hmul := mul_le_mul_of_nonneg_right hcR (pow_nonneg hdR (2 * p))
  calc
    (Nat.card {ε : Fin r → SignType // AbsReach r d ε} : ℝ) * (d : ℝ) ^ (2 * p) ≤
        (4 * Nat.card {ε : Fin r → SignType // EndAbove r d ε} : ℝ) *
          (d : ℝ) ^ (2 * p) := hmul
    _ = 4 * ((Nat.card {ε : Fin r → SignType // EndAbove r d ε} : ℝ) *
        (d : ℝ) ^ (2 * p)) := by ring
    _ ≤ 4 * (K * (r : ℝ) ^ p * 3 ^ r) := by gcongr
    _ = 4 * K * (r : ℝ) ^ p * 3 ^ r := by ring

private abbrev Outside (b r q : ℕ) := Fin b ⊕ Fin (q - (b + r))

private def blockCoord {b r q : ℕ} (h : b + r ≤ q) : Fin q ≃ Fin r ⊕ Outside b r q :=
  let hq : q = b + (r + (q - (b + r))) := by omega
  (finCongr hq).trans <| finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans <|
      (Equiv.sumAssoc _ _ _).symm.trans <|
        (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)

private def signBlockEquiv {b r q : ℕ} (h : b + r ≤ q) :
    (Fin q → SignType) ≃ (Fin r → SignType) × (Outside b r q → SignType) :=
  (Equiv.piCongrLeft' (fun _ : Fin q => SignType) (blockCoord h)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private def blockSigns {b r q : ℕ} (h : b + r ≤ q) (ε : Fin q → SignType) :
    Fin r → SignType := (signBlockEquiv h ε).1

private theorem blockSigns_apply {b r q : ℕ} (h : b + r ≤ q) (ε : Fin q → SignType)
    (i : Fin r) : blockSigns h ε i = ε ⟨b + (i : ℕ), by omega⟩ := by
  change ε ((blockCoord h).symm (Sum.inl i)) = _
  congr 1

private theorem sum_blockSigns {b r q : ℕ} (h : b + r ≤ q)
    (P : (Fin r → SignType) → Prop) (A : ℝ≥0∞) :
    (∑ ε : Fin q → SignType, if P (blockSigns h ε) then A else 0) =
      3 ^ (q - r) * ∑ η : Fin r → SignType, if P η then A else 0 := by
  classical
  let e := signBlockEquiv h
  calc
    (∑ ε : Fin q → SignType, if P (blockSigns h ε) then A else 0) =
        ∑ z : (Fin r → SignType) × (Outside b r q → SignType),
          if P z.1 then A else 0 := by
      change (∑ ε : Fin q → SignType, if P (e ε).1 then A else 0) = _
      exact e.sum_comp (fun z : (Fin r → SignType) × (Outside b r q → SignType) =>
        if P z.1 then A else 0)
    _ = ∑ η : Fin r → SignType, ∑ _ζ : Outside b r q → SignType,
          if P η then A else 0 := Fintype.sum_prod_type _
    _ = 3 ^ (q - r) * ∑ η : Fin r → SignType, if P η then A else 0 := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_sum, Fintype.card_fin]
      have hcard : Fintype.card SignType = 3 := rfl
      rw [hcard]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [← Finset.mul_sum]
      congr 2
      omega

private def signOsc (k c : ℕ) {q : ℕ} (ε : Fin q → SignType) : Prop :=
  ∃ i j, j ≤ k ∧ (c : ℤ) ≤
    |((((List.ofFn ε).drop i).take j).map fun e => (e : ℤ)).sum|

private def mappedSum (x : List SignType) : ℤ := (List.map (fun e => (e : ℤ)) x).sum

private def listPrefix (x : List SignType) (n : ℕ) : ℤ := mappedSum (x.take n)

private theorem mappedSum_append (a b : List SignType) :
    mappedSum (a ++ b) = mappedSum a + mappedSum b := by
  simp [mappedSum, List.flatMap_append]

private theorem dot_map_sum_eq (x : List SignType) :
    ((x.map fun e => (e : ℤ)).sum) = mappedSum x := by
  cases x <;> simp [mappedSum]

private theorem listSum_drop_take (x : List SignType) (i j : ℕ) :
    mappedSum ((x.drop i).take j) = listPrefix x (i + j) - listPrefix x i := by
  have h := congrArg mappedSum (List.take_add (l := x) (i := i) (j := j))
  rw [mappedSum_append] at h
  unfold listPrefix
  omega

private theorem listPrefix_ofFn {q : ℕ} (ε : Fin q → SignType) (j : ℕ) :
    listPrefix (List.ofFn ε) j = finPrefix ε j := by
  change listPrefix (List.ofFn ε) j = ∑ i : Fin q, if (i : ℕ) < j then (ε i : ℤ) else 0
  rw [← signSum_ofFn ε j]
  unfold listPrefix mappedSum signSum
  rw [List.Vector.toList_ofFn]
  simp only [List.map_id', List.pure_def]
  simpa only [List.bind_eq_flatMap, List.map_eq_flatMap, List.pure_def] using congrArg List.sum
    (List.map_take (f := fun e : SignType => (e : ℤ)) (l := List.ofFn ε) (i := j))

private theorem listPrefix_clamp (x : List SignType) (n : ℕ) :
    listPrefix x n = listPrefix x (min n x.length) := by
  by_cases hn : n ≤ x.length
  · rw [min_eq_left hn]
  · have hx : x.length ≤ n := by omega
    rw [min_eq_right hx]
    unfold listPrefix
    rw [List.take_of_length_le hx, List.take_of_length_le (le_refl _)]

private theorem listPrefix_take (x : List SignType) {r j : ℕ} (hj : j ≤ r) :
    listPrefix (x.take r) j = listPrefix x j := by
  unfold listPrefix
  rw [List.take_take, min_eq_left hj]

private theorem ofFn_blockSigns {b r q : ℕ} (h : b + r ≤ q) (ε : Fin q → SignType) :
    List.ofFn (blockSigns h ε) = ((List.ofFn ε).drop b).take r := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    omega
  · intro n hn hn'
    simp [blockSigns_apply]

private theorem finPrefix_blockSigns {b r q : ℕ} (h : b + r ≤ q) (ε : Fin q → SignType)
    {j : ℕ} (hj : j ≤ r) :
    finPrefix (blockSigns h ε) j = listPrefix (List.ofFn ε) (b + j) -
      listPrefix (List.ofFn ε) b := by
  rw [← listPrefix_ofFn (blockSigns h ε) j, ofFn_blockSigns, listPrefix_take _ hj]
  exact listSum_drop_take (List.ofFn ε) b j

private theorem half_abs (c d : ℕ) (hd : d = (c + 1) / 2) (A B : ℤ)
    (h : (c : ℤ) ≤ |B - A|) : (d : ℤ) ≤ |A| ∨ (d : ℤ) ≤ |B| := by
  by_contra! hn
  have hA : |A| ≤ (d : ℤ) - 1 := by omega
  have hB : |B| ≤ (d : ℤ) - 1 := by omega
  have htri := abs_sub B A
  subst d
  omega

private def blockLength (q k m : ℕ) := min (2 * k) (q - m * k)

private theorem blockStartLe {q k m : ℕ} (h : m * k ≤ q) :
    m * k + blockLength q k m ≤ q := by
  simp only [blockLength]
  omega

private def BadBlock (q k c m : ℕ) (ε : Fin q → SignType) : Prop :=
  ∃ h : m * k ≤ q, AbsReach (blockLength q k m) (((c + 1) / 2 : ℕ) : ℤ)
    (blockSigns (blockStartLe h) ε)

private theorem signOsc_imp_badBlock {q h k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c)
    (hq : q ≤ h) (ε : Fin q → SignType) (hosc : signOsc k c ε) :
    ∃ m ≤ h / k, BadBlock q k c m ε := by
  rcases hosc with ⟨i, j, hj, hsum⟩
  have hi : i < q := by
    by_contra! hi
    have hx : (List.ofFn ε).length ≤ i := by simp; omega
    rw [List.drop_eq_nil_iff.2 hx] at hsum
    simp at hsum
    omega
  let m := i / k
  let b := m * k
  let r := blockLength q k m
  have hdiv := Nat.div_mul_le_self i k
  have hmod := Nat.mod_lt i (show 0 < k by omega)
  have hdm := Nat.div_add_mod i k
  have hdm' : (i / k) * k + i % k = i := by
    rw [Nat.mul_comm]
    exact hdm
  have hbi : b ≤ i := by dsimp [b, m]; omega
  have hbq : b < q := hbi.trans_lt hi
  have hmk : m * k ≤ q := hbq.le
  have hm : m ≤ h / k :=
    (Nat.div_le_div_right hi.le).trans (Nat.div_le_div_right hq)
  refine ⟨m, hm, hmk, ?_⟩
  let a := i - b
  let t := i + j - b
  let t' := min t r
  have haR : a ≤ r := by
    dsimp [a, r, blockLength, b, m]
    omega
  have htR : t' ≤ r := min_le_right _ _
  have hba : b + a = i := by dsimp [a]; omega
  have ht : t ≤ 2 * k := by
    dsimp [t, a, b, m] at *
    omega
  have hbt : b + t' = min (i + j) q := by
    dsimp [t', t, r, blockLength]
    omega
  have hA : finPrefix (blockSigns (blockStartLe hmk) ε) a =
      listPrefix (List.ofFn ε) i - listPrefix (List.ofFn ε) b := by
    rw [finPrefix_blockSigns _ _ haR, hba]
  have hB : finPrefix (blockSigns (blockStartLe hmk) ε) t' =
      listPrefix (List.ofFn ε) (i + j) - listPrefix (List.ofFn ε) b := by
    rw [finPrefix_blockSigns _ _ htR, hbt]
    have hc := listPrefix_clamp (List.ofFn ε) (i + j)
    simp only [List.length_ofFn] at hc
    exact congrArg (fun z => z - listPrefix (List.ofFn ε) b) hc.symm
  have hseg : (c : ℤ) ≤ |listPrefix (List.ofFn ε) (i + j) - listPrefix (List.ofFn ε) i| := by
    rw [← listSum_drop_take, ← dot_map_sum_eq]
    exact hsum
  have hdiff : listPrefix (List.ofFn ε) (i + j) - listPrefix (List.ofFn ε) i =
      finPrefix (blockSigns (blockStartLe hmk) ε) t' -
        finPrefix (blockSigns (blockStartLe hmk) ε) a := by
    rw [hA, hB]
    omega
  rw [hdiff] at hseg
  rcases half_abs c ((c + 1) / 2) rfl _ _ hseg with ha | ht'
  · exact ⟨a, haR, ha⟩
  · exact ⟨t', htR, ht'⟩

private theorem card_badBlock_mul_pow_le {q k c m p : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ r : ℕ, ∑ ε : Fin r → SignType,
      (∑ i : Fin r, (ε i : ℝ)) ^ (2 * p) ≤ K * (r : ℝ) ^ p * 3 ^ r) :
    (Nat.card {ε : Fin q → SignType // BadBlock q k c m ε} : ℝ) *
        (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p) ≤
      4 * K * (2 * k : ℝ) ^ p * 3 ^ q := by
  classical
  let d : ℤ := ((c + 1) / 2 : ℕ)
  have hd : 1 ≤ d := by dsimp [d]; omega
  by_cases hm : m * k ≤ q
  · let r := blockLength q k m
    have hr2 : r ≤ 2 * k := min_le_left _ _
    have hrq : r ≤ q := by dsimp [r, blockLength]; omega
    have hB (ε : Fin q → SignType) : BadBlock q k c m ε ↔
        AbsReach r d (blockSigns (blockStartLe hm) ε) := by
      constructor
      · rintro ⟨hm', ha⟩
        exact ha
      · intro ha
        exact ⟨hm, ha⟩
    have hcards := sum_blockSigns (blockStartLe hm) (AbsReach r d) (1 : ℝ≥0∞)
    rw [sum_ite_one_eq_natCard, sum_ite_one_eq_natCard] at hcards
    have hcardsN : Nat.card {ε : Fin q → SignType // BadBlock q k c m ε} =
        3 ^ (q - r) * Nat.card {η : Fin r → SignType // AbsReach r d η} := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hB)]
      exact_mod_cast hcards
    have hlocal := card_absReach_mul_pow_le p r hd hK
    have hpow : (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p) = (d : ℝ) ^ (2 * p) := rfl
    rw [hcardsN, hpow]
    calc
      ((3 ^ (q - r) * Nat.card {η : Fin r → SignType // AbsReach r d η} : ℕ) : ℝ) *
          (d : ℝ) ^ (2 * p) =
          3 ^ (q - r) * ((Nat.card {η : Fin r → SignType // AbsReach r d η} : ℝ) *
            (d : ℝ) ^ (2 * p)) := by push_cast; ring
      _ ≤ 3 ^ (q - r) * (4 * K * (r : ℝ) ^ p * 3 ^ r) := by gcongr
      _ = 4 * K * (r : ℝ) ^ p * 3 ^ q := by
        have hpow3 : (3 : ℝ) ^ (q - r) * 3 ^ r = 3 ^ q := by
          rw [← pow_add]
          congr 1
          omega
        calc
          (3 : ℝ) ^ (q - r) * (4 * K * (r : ℝ) ^ p * 3 ^ r) =
              4 * K * (r : ℝ) ^ p * (3 ^ (q - r) * 3 ^ r) := by ring
          _ = 4 * K * (r : ℝ) ^ p * 3 ^ q := by rw [hpow3]
      _ ≤ 4 * K * (2 * k : ℝ) ^ p * 3 ^ q := by
        have hr : (r : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hr2
        gcongr
  · have hempty : IsEmpty {ε : Fin q → SignType // BadBlock q k c m ε} := by
      constructor
      rintro ⟨ε, hm', _⟩
      exact hm hm'
    have hzero : Nat.card {ε : Fin q → SignType // BadBlock q k c m ε} = 0 :=
      Nat.card_eq_zero.2 (Or.inl hempty)
    rw [hzero]
    simp only [Nat.cast_zero, zero_mul]
    positivity

private theorem card_subtype_exists_le {ι : Type*} [Fintype ι] (M : ℕ)
    (B : ι → Prop) (P : Fin M → ι → Prop) (h : ∀ x, B x → ∃ m, P m x) :
    Nat.card {x // B x} ≤ ∑ m : Fin M, Nat.card {x // P m x} := by
  classical
  let s := Finset.univ.filter B
  let t : Fin M → Finset ι := fun m => Finset.univ.filter (P m)
  have hs : s ⊆ Finset.univ.biUnion t := by
    intro x hx
    have hxB : B x := (Finset.mem_filter.1 hx).2
    obtain ⟨m, hm⟩ := h x hxB
    exact Finset.mem_biUnion.2
      ⟨m, Finset.mem_univ m, Finset.mem_filter.2 ⟨Finset.mem_univ x, hm⟩⟩
  have hcard := (Finset.card_le_card hs).trans (Finset.card_biUnion_le (s := Finset.univ) (t := t))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [s, t, Finset.sum_const_zero, Finset.mem_univ, Finset.sum_biUnion] using hcard

private theorem card_signOsc_mul_pow_le {q h k c p : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c)
    (hq : q ≤ h) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ r : ℕ, ∑ ε : Fin r → SignType,
      (∑ i : Fin r, (ε i : ℝ)) ^ (2 * p) ≤ K * (r : ℝ) ^ p * 3 ^ r) :
    (Nat.card {ε : Fin q → SignType // signOsc k c ε} : ℝ) *
        (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p) ≤
      (h / k + 1 : ℕ) * (4 * K * (2 * k : ℝ) ^ p * 3 ^ q) := by
  classical
  have hsub : Nat.card {ε : Fin q → SignType // signOsc k c ε} ≤
      ∑ m : Fin (h / k + 1), Nat.card {ε : Fin q → SignType // BadBlock q k c m ε} := by
    apply card_subtype_exists_le
    intro ε hosc
    obtain ⟨m, hm, hbad⟩ := signOsc_imp_badBlock hk hc hq ε hosc
    exact ⟨⟨m, by omega⟩, hbad⟩
  have hsubR : (Nat.card {ε : Fin q → SignType // signOsc k c ε} : ℝ) ≤
      ∑ m : Fin (h / k + 1), Nat.card {ε : Fin q → SignType // BadBlock q k c m ε} := by
    exact_mod_cast hsub
  simp only [Nat.cast_sum] at hsubR
  have hmul := mul_le_mul_of_nonneg_right hsubR
    (pow_nonneg (by positivity : 0 ≤ (((c + 1) / 2 : ℕ) : ℝ)) (2 * p))
  calc
    (Nat.card {ε : Fin q → SignType // signOsc k c ε} : ℝ) *
        (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p) ≤
        (∑ m : Fin (h / k + 1), Nat.card {ε : Fin q → SignType // BadBlock q k c m ε} : ℝ) *
          (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p) := hmul
    _ = ∑ m : Fin (h / k + 1),
        (Nat.card {ε : Fin q → SignType // BadBlock q k c m ε} : ℝ) *
          (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p) := by rw [Finset.sum_mul]
    _ ≤ ∑ _m : Fin (h / k + 1), 4 * K * (2 * k : ℝ) ^ p * 3 ^ q := by
      exact Finset.sum_le_sum fun m _ => card_badBlock_mul_pow_le hk hc hK0 hK
    _ = (h / k + 1 : ℕ) * (4 * K * (2 * k : ℝ) ^ p * 3 ^ q) := by simp

private theorem card_signOsc_le {q h k c p : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hq : q ≤ h)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ r : ℕ, ∑ ε : Fin r → SignType,
      (∑ i : Fin r, (ε i : ℝ)) ^ (2 * p) ≤ K * (r : ℝ) ^ p * 3 ^ r) :
    (Nat.card {ε : Fin q → SignType // signOsc k c ε} : ℝ) ≤
      (h / k + 1 : ℕ) * 4 * K * (2 * k : ℝ) ^ p /
        (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p) * 3 ^ q := by
  have hmul := card_signOsc_mul_pow_le hk hc hq hK0 hK
  have hd0 : 0 < (((c + 1) / 2 : ℕ) : ℝ) := by
    have : 1 ≤ (c + 1) / 2 := by omega
    exact_mod_cast this
  have hdiv := (le_div_iff₀ (pow_pos hd0 (2 * p))).2 hmul
  calc
    (Nat.card {ε : Fin q → SignType // signOsc k c ε} : ℝ) ≤
        ((h / k + 1 : ℕ) * (4 * K * (2 * k : ℝ) ^ p * 3 ^ q)) /
          (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p) := hdiv
    _ = (h / k + 1 : ℕ) * 4 * K * (2 * k : ℝ) ^ p /
        (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p) * 3 ^ q := by ring

private theorem analytic_factor_le {h k c p : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c)
    {K : ℝ} (hK0 : 0 ≤ K) :
    (h / k + 1 : ℕ) * 4 * K * (2 * k : ℝ) ^ p /
        (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p) ≤
      (4 * K * 8 ^ p) * ((h : ℝ) / k + 1) * ((k : ℝ) / c ^ 2) ^ p := by
  let d : ℕ := (c + 1) / 2
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hcd : (c : ℝ) ≤ 2 * d := by
    have hcd' : c ≤ 2 * d := by dsimp [d]; omega
    exact_mod_cast hcd'
  have hbase : 2 * (k : ℝ) / (d : ℝ) ^ 2 ≤ 8 * (k : ℝ) / (c : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hdR) (sq_pos_of_pos hcR)]
    have hc2 : (c : ℝ) ^ 2 ≤ 4 * (d : ℝ) ^ 2 := by nlinarith
    have hk0 : 0 ≤ (k : ℝ) := hkR.le
    have hm := mul_nonneg hk0 (sub_nonneg.2 hc2)
    nlinarith
  have hpow : (2 * (k : ℝ)) ^ p / (d : ℝ) ^ (2 * p) ≤
      8 ^ p * ((k : ℝ) / (c : ℝ) ^ 2) ^ p := by
    have hp := pow_le_pow_left₀ (by positivity) hbase p
    simp only [div_pow, pow_mul, mul_pow] at hp ⊢
    convert hp using 1; ring
  have hM : ((h / k + 1 : ℕ) : ℝ) ≤ (h : ℝ) / k + 1 := by
    have hdiv : ((h / k : ℕ) : ℝ) ≤ (h : ℝ) / k := Nat.cast_div_le
    push_cast
    linarith
  calc
    (h / k + 1 : ℕ) * 4 * K * (2 * k : ℝ) ^ p /
        (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p) =
        (4 * K * ((h / k + 1 : ℕ) : ℝ)) *
          ((2 * (k : ℝ)) ^ p / (d : ℝ) ^ (2 * p)) := by ring
    _ ≤ (4 * K * ((h : ℝ) / k + 1)) * (8 ^ p * ((k : ℝ) / (c : ℝ) ^ 2) ^ p) := by
      gcongr
    _ = (4 * K * 8 ^ p) * ((h : ℝ) / k + 1) * ((k : ℝ) / c ^ 2) ^ p := by ring

/-- The labels move by at least `c` in at most `k` consecutive steps of the line. -/
def Oscillates (k c : ℕ) (l : List SpineStep) : Prop :=
  ∃ i j, j ≤ k ∧ (c : ℤ) ≤ |(((l.drop i).take j).map fun a => (a.incr : ℤ)).sum|

private theorem badSpineSum_osc_le {q h k c p n : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c)
    (hq : q ≤ h) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ r : ℕ, ∑ ε : Fin r → SignType,
      (∑ i : Fin r, (ε i : ℝ)) ^ (2 * p) ≤ K * (r : ℝ) ^ p * 3 ^ r) :
    badSpineSum q n (signOsc k c) ≤
      ENNReal.ofReal ((h / k + 1 : ℕ) * 4 * K * (2 * k : ℝ) ^ p /
        (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p)) * badSpineSum q n (fun _ => True) := by
  let D : ℝ := (h / k + 1 : ℕ) * 4 * K * (2 * k : ℝ) ^ p /
    (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p)
  have hd0 : 0 < (((c + 1) / 2 : ℕ) : ℝ) := by
    have hd : 1 ≤ (c + 1) / 2 := by omega
    exact_mod_cast hd
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcR := card_signOsc_le hk hc hq hK0 hK
  have hcE := ENNReal.ofReal_le_ofReal hcR
  have hcE' : (Nat.card {ε : Fin q → SignType // signOsc k c ε} : ℝ≥0∞) ≤
      ENNReal.ofReal D * 3 ^ q := by
    simpa only [D, ENNReal.ofReal_natCast, ENNReal.ofReal_mul hD,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat] using hcE
  exact badSpineSum_le hcE'

private theorem ofFn_vectorIncrements {q : ℕ} (v : List.Vector SpineStep q) :
    List.ofFn (vectorIncrements v) = v.toList.map fun a => a.incr := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [vectorIncrements, List.Vector.get_eq_get_toList]

private theorem mappedSum_map_incr (x : List SpineStep) :
    mappedSum (x.map fun a => a.incr) = (x.map fun a => (a.incr : ℤ)).sum := by
  induction x with
  | nil => rfl
  | cons a x ih =>
      change (a.incr : ℤ) + mappedSum (x.map fun a => a.incr) =
        (a.incr : ℤ) + (x.map fun a => (a.incr : ℤ)).sum
      rw [ih]

private theorem mappedSum_take_drop_map_incr (x : List SpineStep) (i j : ℕ) :
    mappedSum (((x.map fun a => a.incr).drop i).take j) =
      (((x.drop i).take j).map fun a => (a.incr : ℤ)).sum := by
  rw [← List.map_drop, ← List.map_take, mappedSum_map_incr]

private theorem oscillates_vector_iff {q : ℕ} (k c : ℕ) (v : List.Vector SpineStep q) :
    Oscillates k c v.toList ↔ signOsc k c (vectorIncrements v) := by
  unfold Oscillates signOsc
  rw [ofFn_vectorIncrements]
  simp_rw [dot_map_sum_eq]
  simp only [List.map_drop, List.map_take]
  simp_rw [mappedSum_take_drop_map_incr]
  simp only [← List.map_drop, ← List.map_take]

private theorem oscTotal_eq (n h k c : ℕ) :
    ∑' u : List SpineStep × IncrementTree,
      (if (assemble u.1 u.2).numNodes = n ∧ u.1.length ≤ h ∧ Oscillates k c u.1 then
        (assemble u.1 u.2).weight else 0) =
      ∑' q : ℕ, if q ≤ h then badSpineSum q n (signOsc k c) else 0 := by
  rw [tsum_list_spine_eq]
  apply tsum_congr
  intro q
  by_cases hq : q ≤ h
  · simp only [hq, ite_true, badSpineSum]
    apply tsum_congr
    intro v
    apply tsum_congr
    intro R
    have hv : v.toList.length = q := v.2
    rw [hv]
    simp only [hq, true_and]
    rw [oscillates_vector_iff]
  · simp [hq]

private theorem allTotal_eq (n : ℕ) :
    ∑' u : List SpineStep × IncrementTree,
      (if (assemble u.1 u.2).numNodes = n then (assemble u.1 u.2).weight else 0) =
      ∑' q : ℕ, badSpineSum q n (fun _ => True) := by
  rw [tsum_list_spine_eq]
  apply tsum_congr
  intro q
  simp [badSpineSum]

private theorem allTotal_tree (n : ℕ) :
    ∑' u : List SpineStep × IncrementTree,
      (if (assemble u.1 u.2).numNodes = n then (assemble u.1 u.2).weight else 0) =
        ((n + 1 : ℕ) : ℝ≥0∞) *
          ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0 := by
  rw [tsum_assemble_eq (fun T => if T.numNodes = n then T.weight else 0),
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro T
  by_cases hT : T.numNodes = n <;> simp [hT]

private theorem oscTotal_le_main {p : ℕ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ r : ℕ, ∑ ε : Fin r → SignType,
      (∑ i : Fin r, (ε i : ℝ)) ^ (2 * p) ≤ K * (r : ℝ) ^ p * 3 ^ r)
    (n h k c : ℕ) (hk : 1 ≤ k) (hc : 1 ≤ c) :
    ∑' u : List SpineStep × IncrementTree,
      (if (assemble u.1 u.2).numNodes = n ∧ u.1.length ≤ h ∧ Oscillates k c u.1 then
        (assemble u.1 u.2).weight else 0) ≤
      ENNReal.ofReal ((4 * K * 8 ^ p) * ((h : ℝ) / k + 1) * ((k : ℝ) / c ^ 2) ^ p) *
        ((n + 1) * ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) := by
  let D : ℝ := (h / k + 1 : ℕ) * 4 * K * (2 * k : ℝ) ^ p /
    (((c + 1) / 2 : ℕ) : ℝ) ^ (2 * p)
  have hd0 : 0 < (((c + 1) / 2 : ℕ) : ℝ) := by
    have hd : 1 ≤ (c + 1) / 2 := by omega
    exact_mod_cast hd
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hfactor : D ≤ (4 * K * 8 ^ p) * ((h : ℝ) / k + 1) * ((k : ℝ) / c ^ 2) ^ p :=
    analytic_factor_le hk hc hK0
  calc
    (∑' u : List SpineStep × IncrementTree,
      (if (assemble u.1 u.2).numNodes = n ∧ u.1.length ≤ h ∧ Oscillates k c u.1 then
        (assemble u.1 u.2).weight else 0)) =
        ∑' q : ℕ, if q ≤ h then badSpineSum q n (signOsc k c) else 0 := oscTotal_eq n h k c
    _ ≤ ∑' q : ℕ, if q ≤ h then
        ENNReal.ofReal D * badSpineSum q n (fun _ => True) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro q
      by_cases hq : q ≤ h
      · simp only [hq, ite_true]
        exact badSpineSum_osc_le hk hc hq hK0 hK
      · simp [hq]
    _ = ENNReal.ofReal D * ∑' q : ℕ, if q ≤ h then
        badSpineSum q n (fun _ => True) else 0 := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro q
      by_cases hq : q ≤ h <;> simp [hq]
    _ ≤ ENNReal.ofReal D * ∑' q : ℕ, badSpineSum q n (fun _ => True) := by
      apply mul_le_mul_right
      apply ENNReal.tsum_le_tsum
      intro q
      by_cases hq : q ≤ h <;> simp [hq]
    _ = ENNReal.ofReal D * ∑' u : List SpineStep × IncrementTree,
        (if (assemble u.1 u.2).numNodes = n then (assemble u.1 u.2).weight else 0) := by
      rw [allTotal_eq]
    _ = ENNReal.ofReal D * (((n + 1 : ℕ) : ℝ≥0∞) *
        ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) := by rw [allTotal_tree]
    _ ≤ ENNReal.ofReal ((4 * K * 8 ^ p) * ((h : ℝ) / k + 1) * ((k : ℝ) / c ^ 2) ^ p) *
        ((n + 1) * ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) := by
      simp only [Nat.cast_add, Nat.cast_one]
      apply mul_le_mul_left
      exact ENNReal.ofReal_le_ofReal hfactor

/-- **Labels along the ancestral lines.** Among the vertices of height at most `h` of the trees with
`n` edges, those whose ancestral line has an oscillation at least `c` in `k` steps are a
proportion of order at most `(h / k + 1) (k / c ^ 2) ^ p`. -/
theorem exists_tsum_oscillates_le (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n h k c : ℕ, 1 ≤ k → 1 ≤ c →
    ∑' u : List SpineStep × IncrementTree,
      (if (assemble u.1 u.2).numNodes = n ∧ u.1.length ≤ h ∧ Oscillates k c u.1 then
        (assemble u.1 u.2).weight else 0) ≤
      ENNReal.ofReal (C * (h / k + 1) * ((k : ℝ) / c ^ 2) ^ p) *
        ((n + 1) * ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) := by
  obtain ⟨K, hK⟩ := exists_sum_signType_pow_le p
  let K' := max K 1
  have hK0 : 0 ≤ K' := le_trans (by norm_num) (le_max_right _ _)
  have hmoment (r : ℕ) : ∑ ε : Fin r → SignType,
      (∑ i : Fin r, (ε i : ℝ)) ^ (2 * p) ≤ K' * (r : ℝ) ^ p * 3 ^ r := by
    have h := hK (Fin r) Finset.univ (fun _ => 1) (by simp)
    have hle : K * (r : ℝ) ^ p * 3 ^ r ≤ K' * (r : ℝ) ^ p * 3 ^ r := by
      have hKK : K ≤ K' := le_max_left _ _
      gcongr
    have h' : (∑ ε : Fin r → SignType, (∑ i : Fin r, (ε i : ℝ)) ^ (2 * p)) ≤
        K * (r : ℝ) ^ p * 3 ^ r := by simpa using h
    exact h'.trans hle
  refine ⟨4 * K' * 8 ^ p, by positivity, fun n h k c hk hc => ?_⟩
  exact oscTotal_le_main hK0 hmoment n h k c hk hc

end IncrementTree

end BrownianMap

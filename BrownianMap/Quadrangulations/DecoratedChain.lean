/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FreeTree
public import BrownianMap.Quadrangulations.FreeTreeEstimates
public import BrownianMap.Quadrangulations.SpineChain
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Decorated paths of the spine chain

A decorated path records the independent increment trees carried by the states of the spine chain.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap.SpineChain

/-- The weight of a path of the chain from `i` whose states carry independent trees: an element
`(T, j)` of the list gives the tree carried by the current state and the next state. -/
noncomputable def decWeight : ℕ → List (IncrementTree × ℕ) → ℝ≥0∞
  | _, [] => 1
  | i, (T, j) :: q => T.weight * ENNReal.ofReal (prob i j) * decWeight j q

/-- The decorated path from `i` ends at its first visit of `b`. -/
def IsDecVisit (b i : ℕ) (q : List (IncrementTree × ℕ)) : Prop := IsFirstVisit b i (q.map Prod.snd)

/-- Whether a decorated path ends at its first visit of `b` is decidable. -/
instance decidableIsDecVisit (b i : ℕ) (q : List (IncrementTree × ℕ)) :
    Decidable (IsDecVisit b i q) :=
  inferInstanceAs (Decidable (IsFirstVisit b i (q.map Prod.snd)))

/-- The list of decorated states associated with a state list and a tree per state. -/
private def decList (p : List ℕ) (T : Fin p.length → IncrementTree) : List (IncrementTree × ℕ) :=
  List.ofFn fun i => (T i, p.get i)

private lemma decList_map_snd (p : List ℕ) (T : Fin p.length → IncrementTree) :
    (decList p T).map Prod.snd = p := by
  unfold decList
  rw [List.map_ofFn]
  simp [Function.comp_def]

private lemma decWeight_cons (i : ℕ) (T : IncrementTree) (j : ℕ) (q : List (IncrementTree × ℕ)) :
    decWeight i ((T, j) :: q) = T.weight * ENNReal.ofReal (prob i j) * decWeight j q := rfl

/-- The equivalence between a tuple of trees and a tree per state of a fixed state list. -/
private def decEquiv (p : List ℕ) :
    (Fin p.length → IncrementTree) ≃ {q : List (IncrementTree × ℕ) // q.map Prod.snd = p} where
  toFun T := ⟨decList p T, decList_map_snd p T⟩
  invFun q := fun i =>
    (q.1.get ⟨i.1, by
      have h := congrArg List.length q.2
      simp only [List.length_map] at h
      omega⟩).1
  left_inv T := by
    funext i
    simp [decList]
  right_inv q := by
    apply Subtype.ext
    have hlen : q.1.length = p.length := by
      have h := congrArg List.length q.2
      simpa using h
    change decList p (fun i : Fin p.length => (q.1.get ⟨i.1, by omega⟩).1) = q.1
    unfold decList
    apply List.ext_get
    · simp [hlen]
    · intro n h1 h2
      simp only [List.get_ofFn]
      apply Prod.ext
      · simp
      · have hh := congrArg (fun l : List ℕ => l[n]?) q.2
        have hn1 : n < p.length := by simpa [hlen] using h2
        simp only [List.getElem?_map, List.getElem?_eq_getElem hn1,
          List.getElem?_eq_getElem h2] at hh
        exact (Option.some.inj hh).symm

/-- The weight of a decorated state list factors into the state-path probability and the tree
weights. -/
private lemma decWeight_decList (a : ℕ) (p : List ℕ) (T : Fin p.length → IncrementTree) :
    decWeight a (decList p T) =
      ENNReal.ofReal (pathProb a p) * ∏ i : Fin p.length, (T i).weight := by
  induction p generalizing a with
  | nil =>
    simp [decList, decWeight, pathProb]
  | cons j p ih =>
    let T₀ : IncrementTree := T 0
    let T' : Fin p.length → IncrementTree := fun i => T i.succ
    have hfun : (fun i : Fin (j :: p).length => (T i, (j :: p).get i)) =
        Fin.cons (T 0, j) (fun i : Fin p.length => (T i.succ, p.get i)) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro k
        simp
    have hlist : decList (j :: p) T = (T₀, j) :: decList p T' := by
      unfold decList
      rw [hfun, List.ofFn_cons]
    rw [hlist, decWeight_cons, ih j T', pathProb]
    rw [ENNReal.ofReal_mul (prob_nonneg a j)]
    have hprod : (∏ i : Fin (j :: p).length, (T i).weight) =
        T₀.weight * ∏ i : Fin p.length, (T' i).weight := by
      change (∏ i : Fin (p.length + 1), (T i).weight) =
        T₀.weight * ∏ i : Fin p.length, (T' i).weight
      rw [Fin.prod_univ_succ]
    rw [hprod]
    ac_rfl

/-- The total weight of a finite family of independent trees is `1`. -/
private lemma tsum_prod_weight_fin (n : ℕ) :
    ∑' T : Fin n → IncrementTree, ∏ i : Fin n, (T i).weight = 1 := by
  induction n with
  | zero =>
      rw [tsum_eq_single (fun i : Fin 0 => i.elim0)]
      · simp
      · intro T hT
        exfalso
        apply hT
        funext i
        exact i.elim0
  | succ n ih =>
      let e : (IncrementTree × (Fin n → IncrementTree)) ≃ (Fin (n + 1) → IncrementTree) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => IncrementTree)
      rw [← e.tsum_eq]
      rw [ENNReal.tsum_prod']
      have hval (p : IncrementTree × (Fin n → IncrementTree)) :
          (∏ i : Fin (n + 1), ((e p) i).weight) =
            p.1.weight * ∏ i : Fin n, (p.2 i).weight := by
        rcases p with ⟨x, U⟩
        have he : e (x, U) = Fin.cons x U := rfl
        rw [he, Fin.prod_univ_succ]
        simp
      simp_rw [hval]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right, IncrementTree.tsum_weight, one_mul, ih]

/-- A finite sum of a coordinate function over independent trees. -/
private lemma tsum_weight_mul_sum_fin (n : ℕ) (φ : IncrementTree → ℝ≥0∞) :
    ∑' T : Fin n → IncrementTree, (∏ i : Fin n, (T i).weight) * ∑ i : Fin n, φ (T i) =
      (n : ℝ≥0∞) * ∑' T : IncrementTree, T.weight * φ T := by
  induction n with
  | zero =>
      rw [tsum_eq_single (fun i : Fin 0 => i.elim0)]
      · simp
      · intro T hT
        exfalso
        apply hT
        funext i
        exact i.elim0
  | succ n ih =>
      let e : (IncrementTree × (Fin n → IncrementTree)) ≃ (Fin (n + 1) → IncrementTree) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => IncrementTree)
      rw [← e.tsum_eq]
      rw [ENNReal.tsum_prod']
      have hval (p : IncrementTree × (Fin n → IncrementTree)) :
          (∏ i : Fin (n + 1), ((e p) i).weight) * ∑ i : Fin (n + 1), φ ((e p) i) =
            (p.1.weight * φ p.1) * (∏ i : Fin n, (p.2 i).weight) +
              p.1.weight * ((∏ i : Fin n, (p.2 i).weight) * ∑ i : Fin n, φ (p.2 i)) := by
        rcases p with ⟨x, U⟩
        have he : e (x, U) = Fin.cons x U := rfl
        rw [he, Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      simp_rw [hval]
      simp_rw [ENNReal.tsum_add]
      have h1 : (∑' x : IncrementTree, ∑' U : Fin n → IncrementTree,
          (x.weight * φ x) * ∏ i : Fin n, (U i).weight) =
          ∑' T : IncrementTree, T.weight * φ T := by
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right, tsum_prod_weight_fin, mul_one]
      have h2 : (∑' x : IncrementTree, ∑' U : Fin n → IncrementTree,
          x.weight * ((∏ i : Fin n, (U i).weight) * ∑ i : Fin n, φ (U i))) =
          (n : ℝ≥0∞) * ∑' T : IncrementTree, T.weight * φ T := by
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right, IncrementTree.tsum_weight, one_mul, ih]
      rw [h1, h2]
      rw [show ((n + 1 : ℕ) : ℝ≥0∞) = (n : ℝ≥0∞) + 1 by norm_cast]
      ring

/-- An equality of lengths gives an equivalence between the corresponding function spaces. -/
private def finCastArrowEquiv {n m : ℕ} (h : n = m) (α : Type*) :
    (Fin n → α) ≃ (Fin m → α) where
  toFun f i := f (Fin.cast h.symm i)
  invFun g j := g (Fin.cast h j)
  left_inv f := by funext j; simp
  right_inv g := by funext i; simp

/-- Splitting the trees of a decorated state list at a concatenation of state lists. -/
private lemma decList_append (p p' : List ℕ) (T₁ : Fin p.length → IncrementTree)
    (T₂ : Fin p'.length → IncrementTree) :
    decList (p ++ p') (fun i => Fin.append T₁ T₂
      (Fin.cast (show (p ++ p').length = p.length + p'.length by simp) i)) =
      decList p T₁ ++ decList p' T₂ := by
  have h : (p ++ p').length = p.length + p'.length := by simp
  unfold decList
  rw [show (fun i : Fin (p ++ p').length => Fin.append T₁ T₂ (Fin.cast h i)) =
    (fun i : Fin (p ++ p').length => Fin.append T₁ T₂ (Fin.cast h i)) from rfl]
  rw [List.ofFn_congr h]
  rw [← List.ofFn_fin_append]
  apply List.ofFn_inj.mpr
  funext i
  apply Prod.ext
  · refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  · have h1 : List.ofFn (fun i : Fin (p.length + p'.length) =>
        (p ++ p').get (Fin.cast h.symm i)) = p ++ p' := by
      rw [← List.ofFn_congr h]
      exact List.ofFn_get (p ++ p')
    have h2 : List.ofFn (Fin.append p.get p'.get) = p ++ p' := by
      simp
    have hget := congrFun (List.ofFn_inj.mp (h1.trans h2.symm)) i
    have hpair : (Fin.append (fun i : Fin p.length => (T₁ i, p.get i))
        (fun i : Fin p'.length => (T₂ i, p'.get i)) i).2 =
        Fin.append p.get p'.get i := by
      refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
    exact hget.trans hpair.symm

/-- Conditioning on the state list splits the sum over trees at a concatenation. -/
private lemma tsum_tree_append (p p' : List ℕ) (F : List (IncrementTree × ℕ) → ℝ≥0∞) :
    ∑' T : Fin (p ++ p').length → IncrementTree,
        (∏ i, (T i).weight) * F (decList (p ++ p') T) =
      ∑' T : Fin p.length → IncrementTree, ∑' T' : Fin p'.length → IncrementTree,
        (∏ i, (T i).weight) * (∏ i, (T' i).weight) * F (decList p T ++ decList p' T') := by
  let h : (p ++ p').length = p.length + p'.length := by simp
  let ec : (Fin (p ++ p').length → IncrementTree) ≃ (Fin (p.length + p'.length) → IncrementTree) :=
    finCastArrowEquiv h IncrementTree
  rw [← ec.symm.tsum_eq]
  let ea : (Fin p.length → IncrementTree) × (Fin p'.length → IncrementTree) ≃
      (Fin (p.length + p'.length) → IncrementTree) :=
    { toFun := fun u => Fin.append u.1 u.2
      invFun := fun f => (fun i => f (Fin.castAdd p'.length i),
        fun j => f (Fin.natAdd p.length j))
      left_inv := by
        rintro ⟨u, v⟩
        ext i
        · simp
        · simp
      right_inv := by
        intro f
        funext i
        refine Fin.addCases ?_ ?_ i
        · intro j; simp
        · intro j; simp }
  let G : (Fin (p.length + p'.length) → IncrementTree) → ℝ≥0∞ := fun c =>
    (∏ i : Fin (p ++ p').length, ((ec.symm c) i).weight) * F (decList (p ++ p') (ec.symm c))
  let g : (Fin p.length → IncrementTree) × (Fin p'.length → IncrementTree) → ℝ≥0∞ :=
    fun u => (∏ i : Fin (p ++ p').length, ((ec.symm (ea u)) i).weight) *
      F (decList (p ++ p') (ec.symm (ea u)))
  change (∑' c, G c) = _
  have hG : (∑' c, G c) = ∑' c, g (ea.symm c) := by
    apply tsum_congr
    intro c
    simp [G, g, ea.apply_symm_apply]
  rw [hG, ea.symm.tsum_eq g]
  have hval (u : (Fin p.length → IncrementTree) × (Fin p'.length → IncrementTree)) :
      g u =
        (∏ i : Fin p.length, (u.1 i).weight) * (∏ i : Fin p'.length, (u.2 i).weight) *
          F (decList p u.1 ++ decList p' u.2) := by
    dsimp only [g]
    rcases u with ⟨T₁, T₂⟩
    have he : ec.symm (ea (T₁, T₂)) =
        fun i => Fin.append T₁ T₂ (Fin.cast h i) := rfl
    rw [he]
    have hprod : (∏ i : Fin (p ++ p').length,
        (Fin.append T₁ T₂ (Fin.cast h i)).weight) =
        (∏ i : Fin p.length, (T₁ i).weight) * (∏ i : Fin p'.length, (T₂ i).weight) := by
      have hre : (∏ i : Fin (p ++ p').length,
          (Fin.append T₁ T₂ (Fin.cast h i)).weight) =
          ∏ i : Fin (p.length + p'.length), (Fin.append T₁ T₂ i).weight := by
        rw [← Fin.prod_congr' (fun i : Fin (p.length + p'.length) =>
          (Fin.append T₁ T₂ i).weight) h]
      rw [hre, Fin.prod_univ_add]
      simp
    rw [hprod, decList_append]
  simp_rw [hval]
  rw [ENNReal.tsum_prod']

/-- The sum of a function on the trees of a decorated state list. -/
private lemma sum_map_decList (p : List ℕ) (T : Fin p.length → IncrementTree)
    (φ : IncrementTree → ℝ≥0∞) :
    ((decList p T).map fun u => φ u.1).sum = ∑ i : Fin p.length, φ (T i) := by
  simp [decList, Function.comp_def, List.map_ofFn, List.sum_ofFn]

/-- Summing over a fiber of the state-list projection. -/
private lemma tsum_fiber_eq (a b : ℕ) (p : List ℕ) (F : List (IncrementTree × ℕ) → ℝ≥0∞) :
    (∑' q : (List.map Prod.snd) ⁻¹' {p},
        (if IsDecVisit b a q.1 then decWeight a q.1 * F q.1 else 0)) =
      if IsFirstVisit b a p then ENNReal.ofReal (pathProb a p) *
        ∑' T : Fin p.length → IncrementTree, (∏ i, (T i).weight) * F (decList p T) else 0 := by
  let e0 : {q : List (IncrementTree × ℕ) // q.map Prod.snd = p} ≃
      (List.map Prod.snd) ⁻¹' {p} :=
    Equiv.subtypeEquivRight (fun q => by simp)
  let e := (decEquiv p).trans e0
  by_cases hp : IsFirstVisit b a p
  · have hsum : (∑' q : (List.map Prod.snd) ⁻¹' {p},
        if IsDecVisit b a q.1 then decWeight a q.1 * F q.1 else 0) =
        ∑' T : Fin p.length → IncrementTree, decWeight a (e T).1 * F (e T).1 := by
      rw [← e.tsum_eq]
      apply tsum_congr
      intro T
      have hq : (e T).1.map Prod.snd = p := (e T).2
      simp [IsDecVisit, hq, hp]
    rw [hsum]
    have hval (T : Fin p.length → IncrementTree) :
        decWeight a (e T).1 * F (e T).1 =
          ENNReal.ofReal (pathProb a p) *
            ((∏ i : Fin p.length, (T i).weight) * F (decList p T)) := by
      have he : (e T).1 = decList p T := rfl
      rw [he, decWeight_decList]
      ring
    simp_rw [hval]
    rw [ENNReal.tsum_mul_left]
    simp [hp]
  · have hzero : ∀ q : (List.map Prod.snd) ⁻¹' {p},
        (if IsDecVisit b a q.1 then decWeight a q.1 * F q.1 else 0) = 0 := by
      intro q
      have hq : q.1.map Prod.snd = p := q.2
      have : ¬ IsDecVisit b a q.1 := by simp [IsDecVisit, hq, hp]
      simp [this]
    have hsum : (∑' q : (List.map Prod.snd) ⁻¹' {p},
        if IsDecVisit b a q.1 then decWeight a q.1 * F q.1 else 0) = 0 := by
      simp [hzero]
    rw [hsum]
    simp [hp]

/-- Given the path, the trees are independent. -/
theorem tsum_decWeight_eq (a b : ℕ) (F : List (IncrementTree × ℕ) → ℝ≥0∞) :
    ∑' q : List (IncrementTree × ℕ), (if IsDecVisit b a q then decWeight a q * F q else 0) =
      ∑' p : List ℕ, if IsFirstVisit b a p then ENNReal.ofReal (pathProb a p) *
        ∑' T : Fin p.length → IncrementTree,
          (∏ i, (T i).weight) * F (List.ofFn fun i => (T i, p.get i)) else 0 := by
  rw [← ENNReal.tsum_fiberwise
    (fun q : List (IncrementTree × ℕ) => if IsDecVisit b a q then decWeight a q * F q else 0)
    (List.map Prod.snd)]
  apply tsum_congr
  intro p
  simpa [decList] using tsum_fiber_eq a b p F

/-- The decorated chain hits an upper level with probability one. -/
theorem tsum_isDecVisit (a b : ℕ) (hab : a ≤ b) :
    ∑' q : List (IncrementTree × ℕ), (if IsDecVisit b a q then decWeight a q else 0) = 1 := by
  have h := tsum_decWeight_eq a b (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have hterm (p : List ℕ) :
      (∑' T : Fin p.length → IncrementTree, ∏ i, (T i).weight) = 1 :=
    tsum_prod_weight_fin p.length
  simp_rw [hterm, mul_one]
  exact tsum_isFirstVisit a b hab

/-- The expected sum of `φ` over the trees carried before the first visit of `b ≥ a` is at most
`3 / 2 * (b ^ 2 - a ^ 2)` times the expectation of `φ`. -/
theorem tsum_isDecVisit_sum_le (a b : ℕ) (hab : a ≤ b) (φ : IncrementTree → ℝ≥0∞) :
    ∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b a q then decWeight a q * (q.map fun u => φ u.1).sum else 0) ≤
      ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2)) *
        ∑' T : IncrementTree, T.weight * φ T := by
  rw [tsum_decWeight_eq a b (fun q => (q.map fun u => φ u.1).sum)]
  let B : ℝ≥0∞ := ∑' T : IncrementTree, T.weight * φ T
  have hinner (p : List ℕ) :
      (∑' T : Fin p.length → IncrementTree,
          (∏ i, (T i).weight) *
            ((List.ofFn fun i => (T i, p.get i)).map fun u => φ u.1).sum) =
        (p.length : ℝ≥0∞) * B := by
    have hsum : ∀ T : Fin p.length → IncrementTree,
        ((List.ofFn fun i => (T i, p.get i)).map fun u => φ u.1).sum =
          ∑ i : Fin p.length, φ (T i) := by
      intro T
      simpa [decList] using sum_map_decList p T φ
    dsimp only [B]
    simp_rw [hsum]
    exact tsum_weight_mul_sum_fin p.length φ
  simp_rw [hinner]
  have hB : (∑' p : List ℕ, if IsFirstVisit b a p then
      ENNReal.ofReal (pathProb a p) * ((p.length : ℝ≥0∞) * B) else 0) =
      (∑' p : List ℕ, if IsFirstVisit b a p then
        ENNReal.ofReal (pathProb a p) * (p.length : ℝ≥0∞) else 0) * B := by
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro p
    by_cases hp : IsFirstVisit b a p
    · simp only [hp, ↓reduceIte]
      ring
    · simp [hp]
  rw [hB]
  exact mul_le_mul_left (tsum_isFirstVisit_length_le a b hab) B

/-- Multiplying a constant by a sum with an indicator. -/
private lemma mul_tsum_if (c : ℝ≥0∞) (P : List ℕ → Prop) [DecidablePred P]
    (f : List ℕ → ℝ≥0∞) :
    c * (∑' p, if P p then f p else 0) = ∑' p, if P p then c * f p else 0 := by
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  by_cases hp : P p <;> simp [hp]

/-- Combining two consecutive finite independent tree families. -/
private lemma tsum_weight_mul_tsum_fiber (p p' : List ℕ) (F : List (IncrementTree × ℕ) → ℝ≥0∞)
    (P : Prop) [Decidable P] (c : ℝ≥0∞) :
    (∑' T : Fin p.length → IncrementTree, if P then c * (∏ i, (T i).weight) *
        (∑' T' : Fin p'.length → IncrementTree, (∏ i, (T' i).weight) *
          F (decList p T ++ decList p' T')) else 0) =
      if P then c * (∑' T : Fin (p ++ p').length → IncrementTree,
        (∏ i, (T i).weight) * F (decList (p ++ p') T)) else 0 := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte]
    have h1 : ∀ T : Fin p.length → IncrementTree,
        c * (∏ i, (T i).weight) *
          (∑' T' : Fin p'.length → IncrementTree, (∏ i, (T' i).weight) *
            F (decList p T ++ decList p' T')) =
        ∑' T' : Fin p'.length → IncrementTree, c * ((∏ i, (T i).weight) *
          ((∏ i, (T' i).weight) * F (decList p T ++ decList p' T'))) := by
      intro T
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro T'
      ring
    simp_rw [h1]
    have hc1 : (∑' T : Fin p.length → IncrementTree, ∑' T' : Fin p'.length → IncrementTree,
        c * ((∏ i, (T i).weight) * ((∏ i, (T' i).weight) *
          F (decList p T ++ decList p' T')))) =
        ∑' T : Fin p.length → IncrementTree, c *
          (∑' T' : Fin p'.length → IncrementTree, (∏ i, (T i).weight) *
            ((∏ i, (T' i).weight) * F (decList p T ++ decList p' T'))) := by
      apply tsum_congr
      intro T
      exact ENNReal.tsum_mul_left
    rw [hc1, ENNReal.tsum_mul_left]
    congr 1
    rw [tsum_tree_append p p' F]
    apply tsum_congr
    intro T
    apply tsum_congr
    intro T'
    ring
  · simp [hP]

/-- The decorated paths before and after the first visit of an intermediate level are
independent. -/
theorem tsum_isDecVisit_append (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (F : List (IncrementTree × ℕ) → ℝ≥0∞) :
    ∑' q : List (IncrementTree × ℕ), (if IsDecVisit c a q then decWeight a q * F q else 0) =
      ∑' q : List (IncrementTree × ℕ), ∑' q' : List (IncrementTree × ℕ),
        if IsDecVisit b a q ∧ IsDecVisit c b q' then
          decWeight a q * decWeight b q' * F (q ++ q') else 0 := by
  let G' : List ℕ → ℝ≥0∞ := fun p =>
    ∑' T : Fin p.length → IncrementTree, (∏ i, (T i).weight) * F (decList p T)
  have hL : (∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit c a q then decWeight a q * F q else 0)) =
      ∑' p : List ℕ, if IsFirstVisit c a p then ENNReal.ofReal (pathProb a p) * G' p else 0 := by
    rw [tsum_decWeight_eq a c F]
    apply tsum_congr
    intro p
    simp [G', decList]
  have hR1 : (∑' q : List (IncrementTree × ℕ), ∑' q' : List (IncrementTree × ℕ),
      if IsDecVisit b a q ∧ IsDecVisit c b q' then
        decWeight a q * decWeight b q' * F (q ++ q') else 0) =
      ∑' q : List (IncrementTree × ℕ), if IsDecVisit b a q then decWeight a q *
        (∑' q' : List (IncrementTree × ℕ),
          if IsDecVisit c b q' then decWeight b q' * F (q ++ q') else 0) else 0 := by
    apply tsum_congr
    intro q
    by_cases hq : IsDecVisit b a q
    · simp only [hq, true_and, ↓reduceIte]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro q'
      by_cases hq' : IsDecVisit c b q'
      · simp only [hq', ↓reduceIte]
        ring
      · simp [hq']
    · simp [hq]
  have hinner (q : List (IncrementTree × ℕ)) :
      (∑' q' : List (IncrementTree × ℕ),
          if IsDecVisit c b q' then decWeight b q' * F (q ++ q') else 0) =
        ∑' p' : List ℕ, if IsFirstVisit c b p' then ENNReal.ofReal (pathProb b p') *
          ∑' T' : Fin p'.length → IncrementTree, (∏ i, (T' i).weight) *
            F (q ++ decList p' T') else 0 := by
    simpa [decList] using tsum_decWeight_eq b c (fun q' => F (q ++ q'))
  have hR2 : (∑' q : List (IncrementTree × ℕ), ∑' q' : List (IncrementTree × ℕ),
      if IsDecVisit b a q ∧ IsDecVisit c b q' then
        decWeight a q * decWeight b q' * F (q ++ q') else 0) =
      ∑' p : List ℕ, if IsFirstVisit b a p then ENNReal.ofReal (pathProb a p) *
        ∑' T : Fin p.length → IncrementTree, (∏ i, (T i).weight) *
          (∑' p' : List ℕ, if IsFirstVisit c b p' then ENNReal.ofReal (pathProb b p') *
            ∑' T' : Fin p'.length → IncrementTree, (∏ i, (T' i).weight) *
              F (decList p T ++ decList p' T') else 0) else 0 := by
    rw [hR1]
    simp_rw [hinner]
    rw [tsum_decWeight_eq a b (fun q => ∑' p' : List ℕ,
      if IsFirstVisit c b p' then ENNReal.ofReal (pathProb b p') *
        ∑' T' : Fin p'.length → IncrementTree, (∏ i, (T' i).weight) *
          F (q ++ decList p' T') else 0)]
    simp only [decList]
  have hcombine (p : List ℕ) :
      (∑' T : Fin p.length → IncrementTree, (∏ i, (T i).weight) *
        (∑' p' : List ℕ, if IsFirstVisit c b p' then ENNReal.ofReal (pathProb b p') *
          ∑' T' : Fin p'.length → IncrementTree, (∏ i, (T' i).weight) *
            F (decList p T ++ decList p' T') else 0)) =
      ∑' p' : List ℕ, if IsFirstVisit c b p' then ENNReal.ofReal (pathProb b p') *
        G' (p ++ p') else 0 := by
    calc
      (∑' T : Fin p.length → IncrementTree, (∏ i, (T i).weight) *
        (∑' p' : List ℕ, if IsFirstVisit c b p' then ENNReal.ofReal (pathProb b p') *
          ∑' T' : Fin p'.length → IncrementTree, (∏ i, (T' i).weight) *
            F (decList p T ++ decList p' T') else 0))
          = ∑' T : Fin p.length → IncrementTree, ∑' p' : List ℕ,
              if IsFirstVisit c b p' then ENNReal.ofReal (pathProb b p') *
                (∏ i, (T i).weight) *
                (∑' T' : Fin p'.length → IncrementTree, (∏ i, (T' i).weight) *
                  F (decList p T ++ decList p' T')) else 0 := by
            apply tsum_congr
            intro T
            rw [mul_tsum_if]
            apply tsum_congr
            intro p'
            by_cases hp' : IsFirstVisit c b p'
            · simp only [hp', ↓reduceIte]
              ring
            · simp [hp']
      _ = ∑' p' : List ℕ, ∑' T : Fin p.length → IncrementTree,
              if IsFirstVisit c b p' then ENNReal.ofReal (pathProb b p') *
                (∏ i, (T i).weight) *
                (∑' T' : Fin p'.length → IncrementTree, (∏ i, (T' i).weight) *
                  F (decList p T ++ decList p' T')) else 0 :=
            ENNReal.tsum_comm
      _ = ∑' p' : List ℕ, if IsFirstVisit c b p' then ENNReal.ofReal (pathProb b p') *
            G' (p ++ p') else 0 := by
            apply tsum_congr
            intro p'
            exact tsum_weight_mul_tsum_fiber p p' F (IsFirstVisit c b p') _
  have hR3 : (∑' q : List (IncrementTree × ℕ), ∑' q' : List (IncrementTree × ℕ),
      if IsDecVisit b a q ∧ IsDecVisit c b q' then
        decWeight a q * decWeight b q' * F (q ++ q') else 0) =
      ∑' p : List ℕ, ∑' p' : List ℕ,
        if IsFirstVisit b a p ∧ IsFirstVisit c b p' then
          ENNReal.ofReal (pathProb a p) * ENNReal.ofReal (pathProb b p') * G' (p ++ p') else 0 := by
    rw [hR2]
    simp_rw [hcombine]
    apply tsum_congr
    intro p
    by_cases hp : IsFirstVisit b a p
    · simp only [hp, true_and, ↓reduceIte]
      rw [mul_tsum_if]
      apply tsum_congr
      intro p'
      by_cases hp' : IsFirstVisit c b p'
      · simp only [hp', ↓reduceIte]
        ring
      · simp [hp']
    · simp [hp]
  rw [hL, hR3]
  exact tsum_isFirstVisit_append a b c hab hbc G'

end BrownianMap.SpineChain

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.LevelMass
public import BrownianMap.Quadrangulations.FirstHit
public import BrownianMap.Quadrangulations.ForestSize

/-!
# Subtrees at a given height and mass near their levels

`tsum_length_eq_subtree_le` bounds the weighted mass of trees with `n` edges and their vertices at
height `H` whose subtree has at most `n - m` edges by `1 / m` times the mass over free trees.
`exists_tsum_subtree_hasThinLevel_le` transfers the thin-level estimate to these subtrees,
uniformly in the height `H`.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap.IncrementTree

private noncomputable def stepWeight (a : SpineStep) : ℝ≥0∞ :=
  3⁻¹ * (a.before.weight * a.after.weight)

private noncomputable def lineWeight (l : List SpineStep) : ℝ≥0∞ :=
  (l.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod

private noncomputable def lineSize (l : List SpineStep) : ℕ :=
  (l.map fun a => a.before.numNodes + a.after.numNodes).sum

private lemma lineSize_cons (a : SpineStep) (l : List SpineStep) :
    lineSize (a :: l) = a.before.numNodes + a.after.numNodes + lineSize l := rfl

private lemma numNodes_assemble' (l : List SpineStep) (R : IncrementTree) :
    (assemble l R).numNodes = lineSize l + l.length + R.numNodes := by
  induction l with
  | nil => simp [assemble, lineSize]
  | cons a l ih =>
    rw [assemble, numNodes_join, BinaryTree.numNodes, ih, lineSize_cons, List.length_cons]
    omega

private noncomputable def listOfLengthEquiv (k : ℕ) :
    {L : List SpineStep // L.length = k} ≃ (Fin k → SpineStep) where
  toFun L i := L.1.get ⟨i.1, by rw [L.2]; exact i.2⟩
  invFun F := ⟨List.ofFn F, List.length_ofFn⟩
  left_inv L := by
    rcases L with ⟨L, hL⟩
    subst hL
    simp
  right_inv F := by
    funext i
    simp

private lemma lineSize_ofFn (k : ℕ) (F : Fin k → SpineStep) :
    lineSize (List.ofFn F) = ∑ i : Fin k, ((F i).before.numNodes + (F i).after.numNodes) := by
  simp [lineSize, List.map_ofFn, List.sum_ofFn, Function.comp_def]

private lemma lineWeight_ofFn (k : ℕ) (F : Fin k → SpineStep) :
    lineWeight (List.ofFn F) = ∏ i : Fin k, stepWeight (F i) := by
  simp [lineWeight, stepWeight, List.map_ofFn, List.prod_ofFn, Function.comp_def]

private lemma tsum_three_inv' : ∑' _x : SignType, (3⁻¹ : ℝ≥0∞) = 1 := by
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card SignType = 3 := by decide
  rw [hcard, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma tsum_pi_three_inv (k : ℕ) :
    ∑' _ε : Fin k → SignType, (∏ _i : Fin k, (3⁻¹ : ℝ≥0∞)) = 1 := by
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Fin k → SignType) = 3 ^ k := by
    rw [Fintype.card_fun]
    simp [show Fintype.card SignType = 3 by decide]
  rw [hcard, nsmul_eq_mul, Finset.prod_const, Finset.card_univ]
  norm_num only [Nat.cast_pow, Nat.cast_ofNat, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow]
  have h3 : (3 : ℝ≥0∞) * 3⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  simp [h3]

private noncomputable def forestPairEquiv (k : ℕ) :
    (Fin k → IncrementTree) × (Fin k → IncrementTree) ≃ (Fin (2 * k) → IncrementTree) :=
  let e1 : (Fin k → IncrementTree) × (Fin k → IncrementTree) ≃
      (Fin k ⊕ Fin k → IncrementTree) :=
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) IncrementTree).symm
  let e2 : (Fin k ⊕ Fin k → IncrementTree) ≃ (Fin (k + k) → IncrementTree) :=
    Equiv.piCongrLeft (fun _ => IncrementTree) finSumFinEquiv
  let e3 : (Fin (k + k) → IncrementTree) ≃ (Fin (2 * k) → IncrementTree) :=
    Equiv.piCongrLeft (fun _ => IncrementTree) (finCongr (by omega))
  e1.trans (e2.trans e3)

private lemma forestPairEquiv_apply_inl (k : ℕ) (b c : Fin k → IncrementTree)
    (i : Fin k) :
    forestPairEquiv k (b, c)
      (finCongr (by omega : k + k = 2 * k) (finSumFinEquiv (Sum.inl i))) = b i := by
  simp only [forestPairEquiv, Equiv.trans_apply]
  rw [Equiv.piCongrLeft_apply_apply (fun _ => IncrementTree)
    (finCongr (by omega : k + k = 2 * k))]
  rw [Equiv.piCongrLeft_apply_apply (fun _ => IncrementTree) finSumFinEquiv]
  simp [Equiv.sumArrowEquivProdArrow]

private lemma forestPairEquiv_apply_inr (k : ℕ) (b c : Fin k → IncrementTree)
    (i : Fin k) :
    forestPairEquiv k (b, c)
      (finCongr (by omega : k + k = 2 * k) (finSumFinEquiv (Sum.inr i))) = c i := by
  simp only [forestPairEquiv, Equiv.trans_apply]
  rw [Equiv.piCongrLeft_apply_apply (fun _ => IncrementTree)
    (finCongr (by omega : k + k = 2 * k))]
  rw [Equiv.piCongrLeft_apply_apply (fun _ => IncrementTree) finSumFinEquiv]
  simp [Equiv.sumArrowEquivProdArrow]

private lemma forestPairEquiv_numNodes (k : ℕ) (b c : Fin k → IncrementTree) :
    forestSize (forestPairEquiv k (b, c)) =
      (∑ i, (b i).numNodes) + (∑ i, (c i).numNodes) := by
  unfold forestSize
  let h : k + k = 2 * k := by omega
  calc
    ∑ j : Fin (2 * k), (forestPairEquiv k (b, c) j).numNodes
        = ∑ i : Fin (k + k),
            (forestPairEquiv k (b, c) (finCongr h i)).numNodes := by
          exact (Equiv.sum_comp (finCongr h)
            (fun j : Fin (2 * k) => (forestPairEquiv k (b, c) j).numNodes)).symm
    _ = ∑ s : Fin k ⊕ Fin k,
          (forestPairEquiv k (b, c) (finCongr h (finSumFinEquiv s))).numNodes := by
          exact (Equiv.sum_comp finSumFinEquiv
            (fun i : Fin (k + k) =>
              (forestPairEquiv k (b, c) (finCongr h i)).numNodes)).symm
    _ = (∑ i, (b i).numNodes) + (∑ i, (c i).numNodes) := by
          rw [Fintype.sum_sum_type]
          simp only [forestPairEquiv_apply_inl, forestPairEquiv_apply_inr]

private lemma forestPairEquiv_prod_weight (k : ℕ) (b c : Fin k → IncrementTree) :
    (∏ j : Fin (2 * k), (forestPairEquiv k (b, c) j).weight) =
      (∏ i, (b i).weight) * (∏ i, (c i).weight) := by
  let h : k + k = 2 * k := by omega
  calc
    (∏ j : Fin (2 * k), (forestPairEquiv k (b, c) j).weight)
        = ∏ i : Fin (k + k),
            (forestPairEquiv k (b, c) (finCongr h i)).weight := by
          exact (Equiv.prod_comp (finCongr h)
            (fun j : Fin (2 * k) => (forestPairEquiv k (b, c) j).weight)).symm
    _ = ∏ s : Fin k ⊕ Fin k,
          (forestPairEquiv k (b, c) (finCongr h (finSumFinEquiv s))).weight := by
          exact (Equiv.prod_comp finSumFinEquiv
            (fun i : Fin (k + k) =>
              (forestPairEquiv k (b, c) (finCongr h i)).weight)).symm
    _ = (∏ i, (b i).weight) * (∏ i, (c i).weight) := by
          rw [Fintype.prod_sum_type]
          simp only [forestPairEquiv_apply_inl, forestPairEquiv_apply_inr]

private lemma tsum_pair_forest_le (H s : ℕ) (hH : 0 < H) :
    ∑' p : (Fin H → IncrementTree) × (Fin H → IncrementTree),
      (if (∑ i, (p.1 i).numNodes) + (∑ i, (p.2 i).numNodes) = s then
        (∏ i, (p.1 i).weight) * (∏ i, (p.2 i).weight) else 0) ≤
      ENNReal.ofReal (2 / (2 * s + 2 * H)) := by
  let e := forestPairEquiv H
  let f : (Fin (2 * H) → IncrementTree) → ℝ≥0∞ := fun F =>
    if forestSize F = s then ∏ i, (F i).weight else 0
  have hcongr : ∀ p : (Fin H → IncrementTree) × (Fin H → IncrementTree),
      (if (∑ i, (p.1 i).numNodes) + (∑ i, (p.2 i).numNodes) = s then
        (∏ i, (p.1 i).weight) * (∏ i, (p.2 i).weight) else 0) = f (e p) := by
    intro p
    rcases p with ⟨b, c⟩
    simp only [f, e, forestPairEquiv_numNodes, forestPairEquiv_prod_weight]
  calc
    ∑' p : (Fin H → IncrementTree) × (Fin H → IncrementTree),
        (if (∑ i, (p.1 i).numNodes) + (∑ i, (p.2 i).numNodes) = s then
          (∏ i, (p.1 i).weight) * (∏ i, (p.2 i).weight) else 0)
        = ∑' p, f (e p) := by exact tsum_congr hcongr
    _ = ∑' F : Fin (2 * H) → IncrementTree, f F := by
          rw [e.tsum_eq]
    _ = ∑' F : Fin (2 * H) → IncrementTree,
          (if forestSize F = s then ∏ i, (F i).weight else 0) := rfl
    _ ≤ ENNReal.ofReal (2 / (2 * s + 2 * H)) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using
            tsum_forest_size_le (2 * H) s (by omega)

private noncomputable def spineStepEquiv :
    SpineStep ≃ IncrementTree × SignType × IncrementTree where
  toFun a := (a.before, a.incr, a.after)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv a := by rcases a with ⟨b, ε, c⟩; rfl
  right_inv p := by rcases p with ⟨b, ε, c⟩; rfl

private noncomputable def spinePiEquiv (k : ℕ) :
    (Fin k → SpineStep) ≃
      ((Fin k → IncrementTree) × (Fin k → IncrementTree)) × (Fin k → SignType) where
  toFun F := ((fun i => (F i).before, fun i => (F i).after), fun i => (F i).incr)
  invFun p i := ⟨p.1.1 i, p.2 i, p.1.2 i⟩
  left_inv F := by
    funext i
    rfl
  right_inv p := by
    rcases p with ⟨⟨b, c⟩, ε⟩
    rfl

private lemma tsum_sign_stepWeight (H s : ℕ) (b c : Fin H → IncrementTree) :
    ∑' _ε : Fin H → SignType,
      (if (∑ i : Fin H, ((b i).numNodes + (c i).numNodes)) = s then
        ∏ i : Fin H, (3⁻¹ * ((b i).weight * (c i).weight)) else 0) =
    (if (∑ i : Fin H, ((b i).numNodes + (c i).numNodes)) = s then
      (∏ i, (b i).weight) * (∏ i, (c i).weight) else 0) := by
  by_cases hcond : (∑ i : Fin H, ((b i).numNodes + (c i).numNodes)) = s
  · simp only [hcond, ite_true]
    have hprod : (∏ i : Fin H, (3⁻¹ * ((b i).weight * (c i).weight))) =
        (∏ _i : Fin H, (3⁻¹ : ℝ≥0∞)) *
          ((∏ i, (b i).weight) * (∏ i, (c i).weight)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [hprod, ENNReal.tsum_mul_right, tsum_pi_three_inv, one_mul]
  · simp [hcond]

private lemma tsum_line_le (H s : ℕ) (hH : 0 < H) :
    ∑' l : List SpineStep,
      (if l.length = H ∧ lineSize l = s then lineWeight l else 0) ≤
      ENNReal.ofReal (2 / (2 * s + 2 * H)) := by
  let g : List SpineStep → ℝ≥0∞ := fun l =>
    if lineSize l = s then lineWeight l else 0
  have hsub : (∑' l : {l : List SpineStep // l.length = H}, g l.1) =
      ∑' l : List SpineStep,
        (if l.length = H ∧ lineSize l = s then lineWeight l else 0) := by
    change (∑' l : {l : List SpineStep | l.length = H}, g l.1) = _
    rw [tsum_subtype {l : List SpineStep | l.length = H} g]
    apply tsum_congr
    intro l
    by_cases hlen : l.length = H
    · by_cases hsize : lineSize l = s <;> simp [g, hlen, hsize]
    · simp [g, hlen]
  rw [← hsub]
  let e := listOfLengthEquiv H
  let f : (Fin H → SpineStep) → ℝ≥0∞ := fun F =>
    if lineSize (List.ofFn F) = s then lineWeight (List.ofFn F) else 0
  have hfin : (∑' F : Fin H → SpineStep, f F) =
      ∑' l : {l : List SpineStep // l.length = H}, g l.1 := by
    rw [← e.tsum_eq f]
    apply tsum_congr
    intro l
    have hval : List.ofFn (e l) = l.1 := congrArg Subtype.val (e.left_inv l)
    simp [f, g, hval]
  rw [← hfin]
  have h1 : ∀ F : Fin H → SpineStep,
      f F =
      (if (∑ i : Fin H, ((F i).before.numNodes + (F i).after.numNodes)) = s then
        ∏ i : Fin H, stepWeight (F i) else 0) := by
    intro F
    simp [f, lineSize_ofFn, lineWeight_ofFn]
  simp_rw [h1]
  let ep := spinePiEquiv H
  let h : ((Fin H → IncrementTree) × (Fin H → IncrementTree)) × (Fin H → SignType) →
      ℝ≥0∞ := fun p =>
    if (∑ i : Fin H, ((p.1.1 i).numNodes + (p.1.2 i).numNodes)) = s then
      ∏ i, stepWeight ⟨p.1.1 i, p.2 i, p.1.2 i⟩ else 0
  have hpi : (∑' F : Fin H → SpineStep,
      (if (∑ i : Fin H, ((F i).before.numNodes + (F i).after.numNodes)) = s then
        ∏ i : Fin H, stepWeight (F i) else 0)) = ∑' p, h p := by
    rw [← ep.tsum_eq h]
    apply tsum_congr
    intro F
    rfl
  rw [hpi]
  change (∑' p : ((Fin H → IncrementTree) × (Fin H → IncrementTree)) ×
    (Fin H → SignType), h p) ≤ _
  simp only [h, stepWeight]
  rw [ENNReal.tsum_prod']
  have hsign : ∀ bc : (Fin H → IncrementTree) × (Fin H → IncrementTree),
      (∑' ε : Fin H → SignType,
        (if (∑ i : Fin H, ((bc.1 i).numNodes + (bc.2 i).numNodes)) = s then
          ∏ i : Fin H, (3⁻¹ * ((bc.1 i).weight * (bc.2 i).weight)) else 0)) =
      (if (∑ i : Fin H, ((bc.1 i).numNodes + (bc.2 i).numNodes)) = s then
        (∏ i, (bc.1 i).weight) * (∏ i, (bc.2 i).weight) else 0) := by
    intro bc
    rcases bc with ⟨b, c⟩
    exact tsum_sign_stepWeight H s b c
  simp_rw [hsign]
  simp_rw [Finset.sum_add_distrib]
  exact tsum_pair_forest_le H s hH

open scoped Classical in
/-- **Subtrees at a given height.** The sum of a function of the subtree of a vertex, over the
trees with `n` edges and their vertices of height `H` whose subtree has at most `n - m` edges, is
at most `1 / m` times its sum over the free trees. -/
theorem tsum_length_eq_subtree_le (n m H : ℕ) (hm : 1 ≤ m)
    (F : IncrementTree → ℝ≥0∞) :
    ∑' u : List SpineStep × IncrementTree,
      (if (assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧ u.2.numNodes + m ≤ n then
        (assemble u.1 u.2).weight * F u.2 else 0) ≤
      (m : ℝ≥0∞)⁻¹ * ∑' R : IncrementTree, R.weight * F R := by
  classical
  have hinner : ∀ R : IncrementTree, R.numNodes + m ≤ n →
      ∑' l : List SpineStep,
        (if (assemble l R).numNodes = n ∧ l.length = H then lineWeight l else 0) ≤
      (m : ℝ≥0∞)⁻¹ := by
    intro R hRm
    by_cases hH : H = 0
    · subst hH
      have hzero : ∀ l : List SpineStep,
          ¬ ((assemble l R).numNodes = n ∧ l.length = 0) := by
        intro l hl
        have hlen : l.length = 0 := hl.2
        have hl_eq : l = [] := List.length_eq_zero_iff.mp hlen
        rw [hl_eq] at hl
        simp only [assemble, List.length_nil] at hl
        omega
      have hz : ∀ l : List SpineStep,
          (if (assemble l R).numNodes = n ∧ l.length = 0 then lineWeight l else 0) = 0 := by
        intro l
        by_cases hc : (assemble l R).numNodes = n ∧ l.length = 0
        · rw [ite_eq_left hc]
          exact absurd hc (hzero l)
        · exact ite_eq_right hc
      simp_rw [hz]
      simp
    · have hHpos : 0 < H := Nat.pos_of_ne_zero hH
      by_cases hlarge : n < R.numNodes + H
      · have hzero : ∀ l : List SpineStep,
            ¬ ((assemble l R).numNodes = n ∧ l.length = H) := by
          intro l hl
          have hnum := numNodes_assemble' l R
          have hlen : l.length = H := hl.2
          omega
        have hz : ∀ l : List SpineStep,
            (if (assemble l R).numNodes = n ∧ l.length = H then lineWeight l else 0) = 0 := by
          intro l
          by_cases hc : (assemble l R).numNodes = n ∧ l.length = H
          · rw [ite_eq_left hc]
            exact absurd hc (hzero l)
          · exact ite_eq_right hc
        simp_rw [hz]
        simp
      · have hnge : R.numNodes + H ≤ n := le_of_not_gt hlarge
        let s := n - R.numNodes - H
        have hrewrite : (∑' l : List SpineStep,
            (if (assemble l R).numNodes = n ∧ l.length = H then lineWeight l else 0)) =
            ∑' l : List SpineStep,
              (if l.length = H ∧ lineSize l = s then lineWeight l else 0) := by
          apply tsum_congr
          intro l
          have hnum := numNodes_assemble' l R
          by_cases hlen : l.length = H
          · have hcond : (assemble l R).numNodes = n ↔ lineSize l = s := by
              constructor
              · intro h
                rw [hnum, hlen] at h
                unfold s
                omega
              · intro h
                rw [hnum, h, hlen]
                unfold s
                omega
            by_cases hs : lineSize l = s
            · have hn : (assemble l R).numNodes = n := hcond.mpr hs
              simp [hlen, hs, hn]
            · have hn : (assemble l R).numNodes ≠ n := fun hh => hs (hcond.mp hh)
              simp [hlen, hs, hn]
          · simp [hlen]
        rw [hrewrite]
        calc
          (∑' l : List SpineStep,
              (if l.length = H ∧ lineSize l = s then lineWeight l else 0))
              ≤ ENNReal.ofReal (2 / (2 * s + 2 * H)) := tsum_line_le H s hHpos
          _ = ENNReal.ofReal (1 / ((n - R.numNodes : ℕ) : ℝ)) := by
              congr 1
              have hsH : s + H = n - R.numNodes := by unfold s; omega
              have hden : (0 : ℝ) < 2 * (s : ℝ) + 2 * (H : ℝ) := by
                have hHreal : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
                positivity
              have hden' : (0 : ℝ) < ((n - R.numNodes : ℕ) : ℝ) := by
                have : 0 < n - R.numNodes := by omega
                exact_mod_cast this
              rw [div_eq_div_iff hden.ne' hden'.ne']
              have hcast : ((n - R.numNodes : ℕ) : ℝ) = (s : ℝ) + (H : ℝ) := by
                exact_mod_cast hsH.symm
              rw [hcast]
              ring
          _ ≤ ENNReal.ofReal (1 / (m : ℝ)) := by
              apply ENNReal.ofReal_le_ofReal
              have hnm : m ≤ n - R.numNodes := by omega
              have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
              have hpos : (0 : ℝ) < ((n - R.numNodes : ℕ) : ℝ) := by
                have : 0 < n - R.numNodes := by omega
                exact_mod_cast this
              have hle : (m : ℝ) ≤ ((n - R.numNodes : ℕ) : ℝ) := by exact_mod_cast hnm
              exact one_div_le_one_div_of_le hmpos hle
          _ = (m : ℝ≥0∞)⁻¹ := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hm)]
              norm_num
  have hcomm : (∑' u : List SpineStep × IncrementTree,
      (if (assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧ u.2.numNodes + m ≤ n then
        (assemble u.1 u.2).weight * F u.2 else 0)) =
      ∑' R : IncrementTree, ∑' l : List SpineStep,
        (if (assemble l R).numNodes = n ∧ l.length = H ∧ R.numNodes + m ≤ n then
          (assemble l R).weight * F R else 0) := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  rw [hcomm]
  calc
    (∑' R : IncrementTree, ∑' l : List SpineStep,
        (if (assemble l R).numNodes = n ∧ l.length = H ∧ R.numNodes + m ≤ n then
          (assemble l R).weight * F R else 0))
        ≤ ∑' R : IncrementTree,
            (if R.numNodes + m ≤ n then (R.weight * F R) * (m : ℝ≥0∞)⁻¹ else 0) := by
          apply ENNReal.tsum_le_tsum
          intro R
          by_cases hRm : R.numNodes + m ≤ n
          · have hfactor : (∑' l : List SpineStep,
                (if (assemble l R).numNodes = n ∧ l.length = H ∧ R.numNodes + m ≤ n then
                  (assemble l R).weight * F R else 0)) =
                (∑' l : List SpineStep,
                  (if (assemble l R).numNodes = n ∧ l.length = H then
                    lineWeight l else 0)) * (R.weight * F R) := by
              have hpt : ∀ l : List SpineStep,
                  (if (assemble l R).numNodes = n ∧ l.length = H ∧ R.numNodes + m ≤ n then
                    (assemble l R).weight * F R else 0) =
                  (if (assemble l R).numNodes = n ∧ l.length = H then lineWeight l else 0) *
                    (R.weight * F R) := by
                intro l
                rw [weight_assemble]
                by_cases hc : (assemble l R).numNodes = n ∧ l.length = H
                · simp only [hc, hRm, and_true, ite_true, lineWeight]
                  ring
                · have hnot : ¬ ((assemble l R).numNodes = n ∧ l.length = H ∧
                      R.numNodes + m ≤ n) := by
                    intro h; exact hc ⟨h.1, h.2.1⟩
                  simp [hc, hnot]
              simp_rw [hpt]
              rw [ENNReal.tsum_mul_right]
            rw [hfactor, ite_eq_left hRm]
            calc
              (∑' l : List SpineStep,
                  (if (assemble l R).numNodes = n ∧ l.length = H then
                    lineWeight l else 0)) * (R.weight * F R)
                  ≤ (m : ℝ≥0∞)⁻¹ * (R.weight * F R) := by
                    exact mul_le_mul_left (hinner R hRm) _
              _ = (R.weight * F R) * (m : ℝ≥0∞)⁻¹ := by rw [mul_comm]
          · have hzero : ∀ l : List SpineStep,
                ¬ ((assemble l R).numNodes = n ∧ l.length = H ∧ R.numNodes + m ≤ n) := by
              intro l h
              exact hRm h.2.2
            have hz : ∀ l : List SpineStep,
                (if (assemble l R).numNodes = n ∧ l.length = H ∧
                    R.numNodes + m ≤ n then (assemble l R).weight * F R else 0) = 0 := by
              intro l
              by_cases hc : (assemble l R).numNodes = n ∧ l.length = H ∧ R.numNodes + m ≤ n
              · rw [ite_eq_left hc]
                exact absurd hc (hzero l)
              · exact ite_eq_right hc
            simp_rw [hz]
            simp [hRm]
    _ ≤ ∑' R : IncrementTree, (R.weight * F R) * (m : ℝ≥0∞)⁻¹ := by
          apply ENNReal.tsum_le_tsum
          intro R
          by_cases hRm : R.numNodes + m ≤ n <;> simp [hRm]
    _ = (∑' R : IncrementTree, R.weight * F R) * (m : ℝ≥0∞)⁻¹ :=
          ENNReal.tsum_mul_right
    _ = (m : ℝ≥0∞)⁻¹ * ∑' R : IncrementTree, R.weight * F R := mul_comm _ _

open scoped Classical in
/-- **Mass near all levels, in the subtrees at a given height.** In a uniform tree with `n` edges,
the subtrees of the vertices of height `H` with at most `(1 - κ) n` edges have mass near all their
levels at the scale `δ n ^ (1 / 4)`, except with a probability of order at most `δ ^ (1 / 4)`,
uniformly in `H`. -/
theorem exists_tsum_subtree_hasThinLevel_le : ∃ c : ℝ, 0 < c ∧
    ∀ a A η κ : ℝ, 0 < a → 0 < η → 0 < κ → κ < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ n₀ : ℕ, ∀ n H : ℕ, n₀ ≤ n →
        ∑' u : List SpineStep × IncrementTree,
          (if (assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧
              (u.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
              u.2.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ)) then
            (assemble u.1 u.2).weight else 0) ≤
          ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ)) *
            ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0 := by
  obtain ⟨c, hc, hmain⟩ := exists_tsum_hasThinLevel_le
  refine ⟨c, hc, ?_⟩
  intro a A η κ ha hη hκ hκ1
  obtain ⟨C₀, hC₀, hbound⟩ := hmain a A η ha hη
  refine ⟨8 * C₀ / κ, by positivity, ?_⟩
  intro δ hδ hδ1
  obtain ⟨K₀, hKbound⟩ := hbound δ hδ hδ1
  refine ⟨max 1 (⌊(max 1 K₀) ^ 4⌋₊ + 1), ?_⟩
  intro n H hn
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have K_ge : max 1 K₀ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hfloor : (⌊(max 1 K₀) ^ 4⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
      have hle : ⌊(max 1 K₀) ^ 4⌋₊ + 1 ≤ n := (le_max_right 1 _).trans hn
      exact_mod_cast hle
    have hlt : (max 1 K₀) ^ 4 < (⌊(max 1 K₀) ^ 4⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow : (max 1 K₀) ^ 4 ≤ (n : ℝ) := by linarith
    have hM0 : 0 ≤ max 1 K₀ := le_trans zero_le_one (le_max_left _ _)
    have hpowroot : ((max 1 K₀) ^ 4 : ℝ) ^ (1 / 4 : ℝ) = max 1 K₀ := by
      rw [← Real.rpow_natCast (max 1 K₀) 4, ← Real.rpow_mul hM0]
      norm_num
    calc max 1 K₀ = ((max 1 K₀) ^ 4 : ℝ) ^ (1 / 4 : ℝ) := hpowroot.symm
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  let K : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hK1 : 1 ≤ K := (le_max_left 1 K₀).trans K_ge
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hK0 : K₀ ≤ K := (le_max_right 1 K₀).trans K_ge
  let m : ℕ := ⌈κ * (n : ℝ)⌉₊
  have hκnpos : 0 < κ * (n : ℝ) := by positivity
  have hm_ge : κ * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hmpos_real : 0 < (m : ℝ) := lt_of_lt_of_le hκnpos hm_ge
  have hm1 : 1 ≤ m := by
    have hm0 : 0 < m := by exact_mod_cast hmpos_real
    omega
  have hround : ∀ j : ℕ, (j : ℝ) ≤ (1 - κ) * (n : ℝ) → j + m ≤ n := by
    intro j hj
    have hceil_lt : (m : ℝ) < κ * (n : ℝ) + 1 := by
      exact Nat.ceil_lt_add_one hκnpos.le
    have hlt : ((j + m : ℕ) : ℝ) < (n : ℝ) + 1 := by
      push_cast
      nlinarith
    have hnatlt : j + m < n + 1 := by exact_mod_cast hlt
    omega
  have hiff_round : ∀ j : ℕ, j + m ≤ n ↔ (j : ℝ) ≤ (1 - κ) * (n : ℝ) := by
    intro j
    constructor
    · intro hj
      have hjR : (j : ℝ) + (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
      nlinarith
    · exact hround j
  have hm_le_n : m ≤ n := by
    have h1κ : 0 < 1 - κ := by linarith
    have h0le : (0 : ℝ) ≤ (1 - κ) * (n : ℝ) := mul_nonneg h1κ.le hnpos.le
    have h := hround 0 (by simpa using h0le)
    simpa using h
  let F : IncrementTree → ℝ≥0∞ := fun R =>
    if R.HasThinLevel a A η c δ K then 1 else 0
  have htarget : (∑' u : List SpineStep × IncrementTree,
      (if (assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧
          (u.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
          u.2.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ)) then
        (assemble u.1 u.2).weight else 0)) =
      ∑' u : List SpineStep × IncrementTree,
        (if (assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧
            u.2.numNodes + m ≤ n then (assemble u.1 u.2).weight * F u.2 else 0) := by
    apply tsum_congr
    intro u
    change (if (assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧
        (u.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
        u.2.HasThinLevel a A η c δ K then (assemble u.1 u.2).weight else 0) =
      (if (assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧
          u.2.numNodes + m ≤ n then
        (assemble u.1 u.2).weight *
          (if u.2.HasThinLevel a A η c δ K then 1 else 0) else 0)
    by_cases hA : (assemble u.1 u.2).numNodes = n
    · by_cases hL : u.1.length = H
      · by_cases hThin : u.2.HasThinLevel a A η c δ K
        · by_cases hD : (u.2.numNodes : ℝ) ≤ (1 - κ) * (n : ℝ)
          · have hDn : u.2.numNodes + m ≤ n := (hiff_round u.2.numNodes).mpr hD
            simp [hA, hL, hThin, hD, hDn]
          · have hDn : ¬ (u.2.numNodes + m ≤ n) := fun hh => hD ((hiff_round _).mp hh)
            simp [hA, hL, hThin, hD, hDn]
        · simp [hA, hL, hThin]
      · simp [hA, hL]
    · simp [hA]
  have hstep := tsum_length_eq_subtree_le n m H hm1 F
  have hFsum : (∑' R : IncrementTree, R.weight * F R) =
      ∑' R : IncrementTree,
        if R.HasThinLevel a A η c δ K then R.weight else 0 := by
    apply tsum_congr
    intro R
    by_cases hR : R.HasThinLevel a A η c δ K <;> simp [F, hR]
  have hmass : (∑' R : IncrementTree, R.weight * F R) ≤
      ENNReal.ofReal (C₀ * δ ^ (1 / 4 : ℝ) / K ^ 2) := by
    rw [hFsum]
    exact hKbound K hK0
  have hm_inv_le : (m : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (1 / (κ * (n : ℝ))) := by
    rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_inv_of_pos hmpos_real]
    apply ENNReal.ofReal_le_ofReal
    simpa [one_div] using one_div_le_one_div_of_le hκnpos hm_ge
  have hK2 : K ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hn0 : 0 ≤ (n : ℝ) := hnpos.le
    rw [show K = (n : ℝ) ^ (1 / 4 : ℝ) from rfl]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn0]
    norm_num
  have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnpos, Real.rpow_one]
  have hreal : (1 / (κ * (n : ℝ))) * (C₀ * δ ^ (1 / 4 : ℝ) / K ^ 2) =
      (8 * C₀ / κ) * δ ^ (1 / 4 : ℝ) * (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) := by
    rw [hK2, hn32]
    have hsqrtpos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hnpos _
    field_simp [hκ.ne', hnpos.ne', hsqrtpos.ne']
  calc
    (∑' u : List SpineStep × IncrementTree,
        (if (assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧
            (u.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
            u.2.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ)) then
          (assemble u.1 u.2).weight else 0))
        = ∑' u : List SpineStep × IncrementTree,
            (if (assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧
                u.2.numNodes + m ≤ n then (assemble u.1 u.2).weight * F u.2 else 0) :=
          htarget
    _ ≤ (m : ℝ≥0∞)⁻¹ * ∑' R : IncrementTree, R.weight * F R := hstep
    _ ≤ ENNReal.ofReal (1 / (κ * (n : ℝ))) *
          ENNReal.ofReal (C₀ * δ ^ (1 / 4 : ℝ) / K ^ 2) := by
          exact mul_le_mul' hm_inv_le hmass
    _ = ENNReal.ofReal ((1 / (κ * (n : ℝ))) * (C₀ * δ ^ (1 / 4 : ℝ) / K ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((8 * C₀ / κ) * δ ^ (1 / 4 : ℝ) *
          (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ)))) := by
          exact congrArg ENNReal.ofReal hreal
    _ = ENNReal.ofReal ((8 * C₀ / κ) * δ ^ (1 / 4 : ℝ)) *
          ENNReal.ofReal (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) := by
          rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((8 * C₀ / κ) * δ ^ (1 / 4 : ℝ)) *
          (∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) := by
          exact mul_le_mul_right (le_tsum_numNodes_eq n hn1) _

end BrownianMap.IncrementTree

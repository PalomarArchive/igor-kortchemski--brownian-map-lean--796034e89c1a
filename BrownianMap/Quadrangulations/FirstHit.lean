/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FreeTree
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Set.Function

/-!
# Cutting an increment tree at the first zero of its contour

The contour labels of an increment tree are cut at the first nonpositive label, giving a bijection
between trees with a nonpositive label and first-hit ancestral lines ended by a tree. This yields
the sum formula over these trees.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap

namespace IncrementTree

/-- The labels read along the contour, corner by corner, when the root has label `x`. A tree with
`n` edges has `2 n + 1` corners, the last one being the final visit of the root. -/
def contourLabels : IncrementTree → ℤ → List ℤ
  | .nil, x => [x]
  | .node ε t s, x => x :: contourLabels t (x + ε) ++ contourLabels s x

/-- The tree obtained by identifying two roots, the children of the first one coming first. -/
def join : IncrementTree → IncrementTree → IncrementTree
  | .nil, s => s
  | .node ε t s', s => .node ε t (join s' s)

/-- Joining two trees adds their numbers of edges. -/
theorem numNodes_join (P Q : IncrementTree) :
    (join P Q).numNodes = P.numNodes + Q.numNodes := by
  induction P with
  | nil => simp [join]
  | node ε t s iht ihs =>
    simp only [join, BinaryTree.numNodes, ihs]
    omega

/-- A step of an ancestral line: the children of the current vertex before the line, seen as a tree
with the same root, the increment of the edge of the line, and the children after the line, seen as
a tree with the same root. -/
structure SpineStep where
  /-- The children before the line. -/
  before : IncrementTree
  /-- The increment along the line. -/
  incr : SignType
  /-- The children after the line. -/
  after : IncrementTree

/-- The tree with an ancestral line described by `l`, from the root, whose last vertex carries the
tree `R`. -/
def assemble : List SpineStep → IncrementTree → IncrementTree
  | [], R => R
  | a :: l, R => join a.before (.node a.incr (assemble l R) a.after)

/-- The line starts from the label `x`, stays positive and stops at its first `0`, and all trees
before the line have positive labels. -/
def IsFirstHit : List SpineStep → ℤ → Prop
  | [], x => x = 0
  | a :: l, x => 0 < x ∧ a.before.AllPos x ∧ IsFirstHit l (x + a.incr)

/-- The contour labels before the last vertex of the line is reached. -/
def exploredLabels : List SpineStep → ℤ → List ℤ
  | [], _ => []
  | a :: l, x => a.before.contourLabels x ++ exploredLabels l (x + a.incr)

/-- The contour labels after the exploration of the tree carried by the last vertex of the line. -/
def unexploredLabels : List SpineStep → ℤ → List ℤ
  | [], _ => []
  | a :: l, x => unexploredLabels l (x + a.incr) ++ a.after.contourLabels x

private theorem contourLabels_nil (x : ℤ) : contourLabels .nil x = [x] := rfl

private theorem contourLabels_node (ε : SignType) (t s : IncrementTree) (x : ℤ) :
    contourLabels (.node ε t s) x = x :: (contourLabels t (x + ε) ++ contourLabels s x) := rfl

/-- The first contour label is the root label, for any default. -/
theorem getD_contourLabels_zero (T : IncrementTree) (x y : ℤ) :
    (T.contourLabels x).getD 0 y = x := by
  cases T <;> simp [contourLabels]

private theorem contourLabels_ne_nil (T : IncrementTree) (x : ℤ) : T.contourLabels x ≠ [] := by
  cases T with
  | nil => simp [contourLabels]
  | node ε t s => simp [contourLabels]

private theorem getLast?_cons_of_ne_nil {α : Type*} (a : α) {l : List α} (h : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons b bs => rfl

private theorem getLast?_contourLabels (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getLast? = some x := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
    rw [contourLabels_node]
    have hs : contourLabels s x ≠ [] := contourLabels_ne_nil s x
    have htail : contourLabels t (x + ε) ++ contourLabels s x ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hs
    rw [getLast?_cons_of_ne_nil x htail, List.getLast?_append]
    simp [ihs]

private theorem getLast_contourLabels (T : IncrementTree) (x : ℤ) (h : T.contourLabels x ≠ []) :
    (T.contourLabels x).getLast h = x := by
  have hx := getLast?_contourLabels T x
  rw [List.getLast?_eq_some_getLast h] at hx
  exact Option.some.inj hx

private theorem dropLast_contourLabels_cons (T : IncrementTree) (x : ℤ) (rest : List ℤ) :
    (T.contourLabels x).dropLast ++ (x :: rest) = T.contourLabels x ++ rest := by
  have hne : T.contourLabels x ≠ [] := contourLabels_ne_nil T x
  have hlast : (T.contourLabels x).getLast hne = x := getLast_contourLabels T x hne
  calc
    (T.contourLabels x).dropLast ++ (x :: rest)
        = (T.contourLabels x).dropLast ++ ([x] ++ rest) := rfl
    _ = ((T.contourLabels x).dropLast ++ [x]) ++ rest := by rw [List.append_assoc]
    _ = ((T.contourLabels x).dropLast ++ [(T.contourLabels x).getLast hne]) ++ rest := by rw [hlast]
    _ = T.contourLabels x ++ rest := by rw [List.dropLast_append_getLast hne]

/-- A tree with `n` edges has `2 n + 1` contour corners. -/
theorem length_contourLabels (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).length = 2 * T.numNodes + 1 := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
    rw [contourLabels_node]
    simp only [List.length_cons, List.length_append, iht, ihs, BinaryTree.numNodes]
    omega

/-- The labels met on the contour are exactly the vertex labels. -/
theorem mem_contourLabels_iff (T : IncrementTree) (x y : ℤ) :
    y ∈ T.contourLabels x ↔ y ∈ T.vertexLabels x := by
  induction T generalizing x with
  | nil => simp [contourLabels, vertexLabels]
  | node ε t s iht ihs =>
    rw [contourLabels_node, vertexLabels_node]
    simp only [List.mem_cons, List.mem_append, Multiset.mem_add]
    rw [iht, ihs]
    have hs : x ∈ vertexLabels s x := self_mem_vertexLabels s x
    constructor
    · rintro (rfl | hy | hy)
      · exact Or.inr hs
      · exact Or.inl hy
      · exact Or.inr hy
    · rintro (hy | hy)
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hy)

/-- Joining two trees concatenates their contours, dropping the repeated final root label of the
first. -/
theorem contourLabels_join (T S : IncrementTree) (x : ℤ) :
    (T.join S).contourLabels x = (T.contourLabels x).dropLast ++ S.contourLabels x := by
  induction T with
  | nil => simp [join, contourLabels]
  | node ε t s' iht ihs =>
    rw [join, contourLabels_node, contourLabels_node, ihs]
    have hs : contourLabels s' x ≠ [] := contourLabels_ne_nil s' x
    have hB : contourLabels t (x + ε) ++ contourLabels s' x ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hs
    rw [List.dropLast_cons_of_ne_nil hB, List.dropLast_append_of_ne_nil hs]
    simp [List.append_assoc]

/-- Joining two trees adds their vertex labels, with the common root counted once more on the
left. -/
theorem vertexLabels_join (T S : IncrementTree) (x : ℤ) :
    x ::ₘ (T.join S).vertexLabels x = T.vertexLabels x + S.vertexLabels x := by
  induction T with
  | nil =>
    rw [join, vertexLabels_nil, Multiset.singleton_add]
  | node ε t s' iht ihs =>
    rw [join, vertexLabels_node, vertexLabels_node]
    calc
      x ::ₘ (vertexLabels t (x + ε) + vertexLabels (join s' S) x)
          = {x} + (vertexLabels t (x + ε) + vertexLabels (join s' S) x) := by
              rw [Multiset.singleton_add]
      _ = vertexLabels t (x + ε) + (x ::ₘ vertexLabels (join s' S) x) := by
              rw [← Multiset.singleton_add]
              ac_rfl
      _ = vertexLabels t (x + ε) + (vertexLabels s' x + vertexLabels S x) := by rw [ihs]
      _ = (vertexLabels t (x + ε) + vertexLabels s' x) + vertexLabels S x := by
              rw [Multiset.add_assoc]

/-- The weight is multiplicative under joining, with a factor `2`. -/
theorem weight_join (T S : IncrementTree) : (T.join S).weight = 2 * (T.weight * S.weight) := by
  induction T with
  | nil =>
    rw [join, weight_nil, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  | node ε t s' iht ihs =>
    rw [join, weight_node, weight_node, ihs]
    ac_rfl

/-- The weight of an assembled tree factors along its ancestral line. -/
theorem weight_assemble (l : List SpineStep) (R : IncrementTree) :
    (assemble l R).weight =
      (l.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod * R.weight := by
  induction l with
  | nil => simp [assemble]
  | cons a l ih =>
    rw [assemble, weight_join, weight_node, ih]
    have h26 : (2 : ℝ≥0∞) * 6⁻¹ = 3⁻¹ := by
      have h6 : (6 : ℝ≥0∞) = 2 * 3 := by norm_num
      rw [h6, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    simp only [List.map_cons, List.prod_cons]
    rw [← h26]
    ac_rfl

/-- The contour of the assembled tree: what comes before the last vertex of the line, its tree, and
what comes after. -/
theorem contourLabels_assemble (l : List SpineStep) (R : IncrementTree) (x : ℤ) :
    (assemble l R).contourLabels x = exploredLabels l x ++
      (R.contourLabels (x + (l.map fun a => (a.incr : ℤ)).sum) ++ unexploredLabels l x) := by
  induction l generalizing x with
  | nil => simp [assemble, exploredLabels, unexploredLabels]
  | cons a l ih =>
    rw [assemble, contourLabels_join, contourLabels_node, dropLast_contourLabels_cons]
    rw [ih (x + a.incr)]
    simp only [exploredLabels, unexploredLabels, List.map_cons, List.sum_cons, add_assoc]
    simp [List.append_assoc]

/-- The label at the end of a first-hit line is zero. -/
theorem IsFirstHit.add_sum_eq_zero {l : List SpineStep} {x : ℤ} (h : IsFirstHit l x) :
    x + (l.map fun a => (a.incr : ℤ)).sum = 0 := by
  induction l generalizing x with
  | nil =>
    simp only [IsFirstHit] at h
    simp [h]
  | cons a l ih =>
    simp only [IsFirstHit] at h
    have h' := ih h.2.2
    simpa [List.map_cons, List.sum_cons, add_assoc] using h'

/-- The explored contour labels of a first-hit line are all positive. -/
theorem IsFirstHit.pos_of_mem_exploredLabels {l : List SpineStep} {x : ℤ} (h : IsFirstHit l x) :
    ∀ y ∈ exploredLabels l x, 0 < y := by
  induction l generalizing x with
  | nil => simp [exploredLabels]
  | cons a l ih =>
    intro y hy
    rw [exploredLabels] at hy
    simp only [List.mem_append] at hy
    rcases hy with hy | hy
    · exact h.2.1 y ((mem_contourLabels_iff a.before x y).1 hy)
    · exact ih h.2.2 y hy

private theorem assemble_not_allPos {l : List SpineStep} {R : IncrementTree} {x : ℤ}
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

private def cut (T : IncrementTree) (x : ℤ) : List SpineStep × IncrementTree :=
  if x = 0 then ([], T)
  else
    match T with
    | .nil => ([], .nil)
    | .node ε t s =>
      if ¬ AllPos t (x + ε) then
        let q := cut t (x + ε)
        ({ before := .nil, incr := ε, after := s } :: q.1, q.2)
      else
        match cut s x with
        | ([], R) => ([], .node ε t R)
        | (a :: l, R) =>
          ({ before := .node ε t a.before, incr := a.incr, after := a.after } :: l, R)

private theorem cut_zero (T : IncrementTree) : cut T 0 = ([], T) := by
  rw [cut.eq_def]
  simp

private theorem cut_node_of_not_allPos (ε : SignType) (t s : IncrementTree) (x : ℤ)
    (hx : x ≠ 0) (ht : ¬ AllPos t (x + ε)) :
    cut (.node ε t s) x =
      ({ before := .nil, incr := ε, after := s } :: (cut t (x + ε)).1, (cut t (x + ε)).2) := by
  simp [cut, hx, ht]

private theorem cut_node_of_allPos (ε : SignType) (t s : IncrementTree) (x : ℤ)
    (hx : x ≠ 0) (ht : AllPos t (x + ε)) :
    cut (.node ε t s) x =
      match cut s x with
      | ([], R) => ([], .node ε t R)
      | (a :: l, R) =>
          ({ before := .node ε t a.before, incr := a.incr, after := a.after } :: l, R) := by
  simp [cut, hx, ht]

private theorem add_signType_nonneg {x : ℤ} (hx : 0 < x) (ε : SignType) : 0 ≤ x + (ε : ℤ) := by
  cases ε <;> simp <;> omega

private theorem IsFirstHit.ne_nil {l : List SpineStep} {x : ℤ} (h : IsFirstHit l x) (hx : x ≠ 0) :
    l ≠ [] := by
  intro hl
  subst hl
  simp only [IsFirstHit] at h
  exact hx h

private theorem cut_join_node_of_not_allPos (P : IncrementTree) (δ : SignType)
    (T Q : IncrementTree) :
    ∀ x : ℤ, 0 < x → AllPos P x → ¬ AllPos T (x + δ) →
      cut (join P (.node δ T Q)) x =
        ({ before := P, incr := δ, after := Q } :: (cut T (x + δ)).1, (cut T (x + δ)).2) := by
  induction P with
  | nil =>
    intro x hx hP hT
    simp only [join]
    rw [cut_node_of_not_allPos δ T Q x hx.ne' hT]
  | node ε b c ihb ihc =>
    intro x hx hP hT
    have hb : AllPos b (x + ε) := ((allPos_node ε b c x).1 hP).1
    have hc : AllPos c x := ((allPos_node ε b c x).1 hP).2
    simp only [join]
    rw [cut_node_of_allPos ε b (join c (.node δ T Q)) x hx.ne' hb]
    rw [ihc x hx hc hT]

private theorem cut_assemble (l : List SpineStep) (R : IncrementTree) :
    ∀ x : ℤ, IsFirstHit l x → cut (assemble l R) x = (l, R) := by
  induction l with
  | nil =>
    intro x h
    simp only [IsFirstHit] at h
    rw [h]
    simp [assemble, cut_zero]
  | cons a l ih =>
    intro x h
    rcases h with ⟨hxpos, hbefore, hrest⟩
    dsimp only [assemble]
    have hT : ¬ AllPos (assemble l R) (x + a.incr) := assemble_not_allPos hrest
    rw [cut_join_node_of_not_allPos a.before a.incr (assemble l R) a.after x hxpos hbefore hT]
    rw [ih (x + a.incr) hrest]

private theorem cut_spec (T : IncrementTree) :
    ∀ x : ℤ, 0 ≤ x → ¬ AllPos T x →
      IsFirstHit (cut T x).1 x ∧ assemble (cut T x).1 (cut T x).2 = T := by
  induction T with
  | nil =>
    intro x hx hT
    simp only [allPos_nil] at hT
    have hx0 : x = 0 := by omega
    rw [hx0, cut_zero]
    simp [IsFirstHit, assemble]
  | node ε t s iht ihs =>
    intro x hx hT
    by_cases hx0 : x = 0
    · rw [hx0, cut_zero]
      simp [IsFirstHit, assemble]
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      by_cases ht : ¬ AllPos t (x + ε)
      · have hxε : 0 ≤ x + (ε : ℤ) := add_signType_nonneg hxpos ε
        obtain ⟨hcut1, hcut2⟩ := iht (x + ε) hxε ht
        rw [cut_node_of_not_allPos ε t s x hx0 ht]
        refine ⟨⟨hxpos, ?_, hcut1⟩, ?_⟩
        · simpa using hxpos
        · simp only [assemble, join, hcut2]
      · have htpos : AllPos t (x + ε) := not_not.mp ht
        have hs_not : ¬ AllPos s x := by
          intro hs
          exact hT ((allPos_node ε t s x).2 ⟨htpos, hs⟩)
        obtain ⟨hcut1, hcut2⟩ := ihs x hx hs_not
        have hne : (cut s x).1 ≠ [] := IsFirstHit.ne_nil hcut1 hx0
        rcases hcs : cut s x with ⟨ql, qR⟩
        rw [hcs] at hcut1 hcut2 hne
        cases ql with
        | nil => exact absurd rfl hne
        | cons a l =>
          rw [cut_node_of_allPos ε t s x hx0 htpos, hcs]
          refine ⟨⟨hxpos, ?_, hcut1.2.2⟩, ?_⟩
          · exact (allPos_node ε t a.before x).2 ⟨htpos, hcut1.2.1⟩
          · rw [assemble, join]
            change BinaryTree.node ε t (assemble (a :: l) qR) = BinaryTree.node ε t s
            rw [hcut2]

/-- Every tree with a label that is not positive is cut in a unique way at the first zero of its
contour. -/
theorem bijOn_assemble (x : ℕ) :
    Set.BijOn (fun q : List SpineStep × IncrementTree => assemble q.1 q.2)
      {q | IsFirstHit q.1 x} {T | ¬ T.AllPos x} := by
  let S : Set (List SpineStep × IncrementTree) := {q | IsFirstHit q.1 (x : ℤ)}
  let T : Set IncrementTree := {T | ¬ T.AllPos (x : ℤ)}
  have hx : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
  have hMaps : Set.MapsTo (fun q : List SpineStep × IncrementTree => assemble q.1 q.2) S T := by
    intro q hq
    exact assemble_not_allPos hq
  have hCutMaps : Set.MapsTo (fun T : IncrementTree => cut T (x : ℤ)) T S := by
    intro T hT
    exact (cut_spec T (x : ℤ) hx hT).1
  have hInv : Set.InvOn (fun T : IncrementTree => cut T (x : ℤ))
      (fun q : List SpineStep × IncrementTree => assemble q.1 q.2) S T := by
    constructor
    · intro q hq
      exact cut_assemble q.1 q.2 (x : ℤ) hq
    · intro T hT
      exact (cut_spec T (x : ℤ) hx hT).2
  simpa only [S, T] using Set.InvOn.bijOn hInv hMaps hCutMaps

open scoped Classical in
/-- The total weight of trees that have a nonpositive label is the sum over their unique first-hit
cuts. -/
theorem tsum_not_allPos_eq (x : ℕ) (F : IncrementTree → ℝ≥0∞) :
    ∑' T : IncrementTree, (if T.AllPos x then 0 else T.weight * F T) =
      ∑' q : List SpineStep × IncrementTree, if IsFirstHit q.1 x then
        (q.1.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod *
          q.2.weight * F (assemble q.1 q.2) else 0 := by
  let S : Set (List SpineStep × IncrementTree) := {q | IsFirstHit q.1 (x : ℤ)}
  let T : Set IncrementTree := {T | ¬ T.AllPos (x : ℤ)}
  have hL : ∑' T : IncrementTree, (if T.AllPos (x : ℤ) then 0 else T.weight * F T) =
      ∑' t : T, t.1.weight * F t.1 := by
    rw [tsum_subtype T (fun T : IncrementTree => T.weight * F T)]
    apply tsum_congr
    intro t
    dsimp only [T]
    by_cases h : t.AllPos (x : ℤ) <;> simp [Set.indicator, h]
  have hR : ∑' q : List SpineStep × IncrementTree, (if IsFirstHit q.1 (x : ℤ) then
        (q.1.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod * q.2.weight *
          F (assemble q.1 q.2) else 0) =
      ∑' q : S, (q.1.1.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod *
        q.1.2.weight * F (assemble q.1.1 q.1.2) := by
    rw [tsum_subtype S (fun q : List SpineStep × IncrementTree =>
      (q.1.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod * q.2.weight *
        F (assemble q.1 q.2))]
    apply tsum_congr
    intro q
    dsimp only [S]
    by_cases h : IsFirstHit q.1 (x : ℤ) <;> simp [Set.indicator, h]
  rw [hL, hR]
  let e : S ≃ T := Set.BijOn.equiv (fun q : List SpineStep × IncrementTree => assemble q.1 q.2) (by
    simpa only [S, T] using bijOn_assemble x)
  rw [← e.tsum_eq (fun t : T => t.1.weight * F t.1)]
  apply tsum_congr
  intro q
  have hcoe : (e q).1 = assemble q.1.1 q.1.2 := rfl
  simp only [hcoe]
  rw [weight_assemble]

end IncrementTree

end BrownianMap

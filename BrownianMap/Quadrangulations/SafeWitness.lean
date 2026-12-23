/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Reroot
public import BrownianMap.Quadrangulations.SafeLine
public import BrownianMap.Quadrangulations.LineModulus

/-!
# Finite witnesses of a common increase time

Heights and labels along the contours of assembled trees, the first visits of vertices, and the
witnesses of a common increase time of the contour.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap.IncrementTree

/-! ### Heights along an assembled tree -/

/-- The heights along the contour before the first visit of the last vertex of an ancestral line. -/
private def exploredHeights : List SpineStep → ℕ → List ℕ
  | [], _ => []
  | a :: l, h => a.before.contourHeights h ++ exploredHeights l (h + 1)

/-- The heights along the contour after the exploration of the tree carried by the last vertex. -/
private def unexploredHeights : List SpineStep → ℕ → List ℕ
  | [], _ => []
  | a :: l, h => unexploredHeights l (h + 1) ++ a.after.contourHeights h

private theorem contourHeights_ne_nil (T : IncrementTree) (h : ℕ) :
    T.contourHeights h ≠ [] := by
  cases T <;> simp [contourHeights]

private theorem getLast?_cons_of_ne_nil {α : Type*} (a : α) {l : List α} (h : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons b bs => rfl

private theorem getLast?_contourHeights (T : IncrementTree) (h : ℕ) :
    (T.contourHeights h).getLast? = some h := by
  induction T generalizing h with
  | nil => simp [contourHeights]
  | node ε t s iht ihs =>
      simp only [contourHeights]
      have hs : contourHeights s h ≠ [] := contourHeights_ne_nil s h
      have htail : contourHeights t (h + 1) ++ contourHeights s h ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ hs
      rw [getLast?_cons_of_ne_nil h htail, List.getLast?_append]
      simp [ihs]

private theorem getLast_contourHeights (T : IncrementTree) (h : ℕ)
    (hne : T.contourHeights h ≠ []) :
    (T.contourHeights h).getLast hne = h := by
  have hx := getLast?_contourHeights T h
  rw [List.getLast?_eq_getLast_of_ne_nil hne] at hx
  exact Option.some.inj hx

private theorem dropLast_contourHeights_cons (T : IncrementTree) (h : ℕ) (rest : List ℕ) :
    (T.contourHeights h).dropLast ++ (h :: rest) = T.contourHeights h ++ rest := by
  have hne : T.contourHeights h ≠ [] := contourHeights_ne_nil T h
  have hlast : (T.contourHeights h).getLast hne = h := getLast_contourHeights T h hne
  calc
    (T.contourHeights h).dropLast ++ (h :: rest)
        = (T.contourHeights h).dropLast ++ ([h] ++ rest) := rfl
    _ = ((T.contourHeights h).dropLast ++ [h]) ++ rest := by rw [List.append_assoc]
    _ = ((T.contourHeights h).dropLast ++ [(T.contourHeights h).getLast hne]) ++ rest := by
          rw [hlast]
    _ = T.contourHeights h ++ rest := by rw [List.dropLast_append_getLast hne]

private theorem contourHeights_add (T : IncrementTree) (h c : ℕ) :
    contourHeights T (h + c) = (contourHeights T h).map (· + c) := by
  induction T generalizing h with
  | nil => simp [contourHeights]
  | node ε t s iht ihs =>
      simp only [contourHeights, List.map_cons, List.map_append]
      have h1 : h + c + 1 = h + 1 + c := by omega
      rw [show (h + c + 1) = (h + 1) + c from by omega, iht, ihs]

private theorem contourHeights_join (P Q : IncrementTree) (h : ℕ) :
    contourHeights (join P Q) h =
      (contourHeights P h).dropLast ++ contourHeights Q h := by
  induction P with
  | nil => simp [join, contourHeights]
  | node ε t s iht ihs =>
      change h :: (contourHeights t (h + 1) ++ contourHeights (join s Q) h) =
        (h :: (contourHeights t (h + 1) ++ contourHeights s h)).dropLast ++ contourHeights Q h
      have hs_ne : contourHeights s h ≠ [] := contourHeights_ne_nil s h
      have htail : contourHeights t (h + 1) ++ contourHeights s h ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ hs_ne
      rw [List.dropLast_cons_of_ne_nil htail, List.dropLast_append_of_ne_nil hs_ne, ihs,
        List.cons_append, ← List.append_assoc]

private theorem contourHeights_assemble_cons (a : SpineStep) (l : List SpineStep)
    (R : IncrementTree) (h : ℕ) :
    (assemble (a :: l) R).contourHeights h =
      a.before.contourHeights h ++
        ((assemble l R).contourHeights (h + 1) ++ a.after.contourHeights h) := by
  rw [assemble, contourHeights_join]
  simp only [contourHeights]
  rw [dropLast_contourHeights_cons a.before h]

private theorem contourHeights_assemble (l : List SpineStep) (R : IncrementTree) (h : ℕ) :
    (assemble l R).contourHeights h =
      exploredHeights l h ++
        (R.contourHeights (h + l.length) ++ unexploredHeights l h) := by
  induction l generalizing h with
  | nil => simp [assemble, exploredHeights, unexploredHeights]
  | cons a l ih =>
      rw [contourHeights_assemble_cons, ih (h + 1)]
      simp only [exploredHeights, unexploredHeights, List.length_cons, List.append_assoc]
      rw [show h + 1 + l.length = h + (l.length + 1) from by omega]

private theorem length_exploredHeights_eq (l : List SpineStep) (h : ℕ) (x : ℤ) :
    (exploredHeights l h).length = (exploredLabels l x).length := by
  induction l generalizing h x with
  | nil => simp [exploredHeights, exploredLabels]
  | cons a l ih =>
      simp only [exploredHeights, exploredLabels, List.length_append]
      rw [length_contourHeights, length_contourLabels, ih]

private theorem exploredHeights_append (l₁ l₂ : List SpineStep) (h : ℕ) :
    exploredHeights (l₁ ++ l₂) h =
      exploredHeights l₁ h ++ exploredHeights l₂ (h + l₁.length) := by
  induction l₁ generalizing h with
  | nil => simp [exploredHeights]
  | cons a l₁ ih =>
      simp only [List.cons_append, exploredHeights, List.length_cons, List.append_assoc]
      rw [ih (h + 1), show h + 1 + l₁.length = h + (l₁.length + 1) from by omega]

private theorem exploredHeights_take_prefix (l : List SpineStep) (j : ℕ) (h : ℕ) :
    ∃ rest, exploredHeights l h = exploredHeights (l.take j) h ++ rest := by
  induction l generalizing j h with
  | nil => exact ⟨[], by simp [exploredHeights]⟩
  | cons a l ih =>
      cases j with
      | zero => exact ⟨exploredHeights (a :: l) h, by simp [exploredHeights]⟩
      | succ j =>
          simp only [List.take_succ_cons, exploredHeights]
          obtain ⟨rest, hrest⟩ := ih j (h + 1)
          refine ⟨rest, ?_⟩
          rw [hrest, List.append_assoc]

private theorem exploredHeights_length_lt_assemble (l : List SpineStep) (R : IncrementTree)
    (h : ℕ) :
    (exploredHeights l h).length < ((assemble l R).contourHeights h).length := by
  rw [contourHeights_assemble, List.length_append, List.length_append]
  have hpos : 0 < (R.contourHeights (h + l.length)).length :=
    List.length_pos_of_ne_nil (contourHeights_ne_nil R _)
  omega

private theorem mem_contourHeights_ge (T : IncrementTree) (h x : ℕ)
    (hx : x ∈ T.contourHeights h) : h ≤ x := by
  induction T generalizing h with
  | nil => simp [contourHeights] at hx; omega
  | node ε t s iht ihs =>
      simp only [contourHeights, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hxt | hxs
      · exact le_rfl
      · have := iht (h + 1) hxt
        omega
      · exact ihs h hxs

private theorem mem_exploredHeights_ge (l : List SpineStep) (h x : ℕ)
    (hx : x ∈ exploredHeights l h) : h ≤ x := by
  induction l generalizing h with
  | nil => simp [exploredHeights] at hx
  | cons a l ih =>
      simp only [exploredHeights, List.mem_append] at hx
      rcases hx with hxb | hxl
      · exact mem_contourHeights_ge a.before h x hxb
      · have := ih (h + 1) hxl
        omega

private theorem getD_contourHeights_ge (T : IncrementTree) (h : ℕ) {r : ℕ}
    (hr : r < (T.contourHeights h).length) :
    h ≤ (T.contourHeights h).getD r 0 := by
  rw [List.getD_eq_getElem _ _ hr]
  exact mem_contourHeights_ge T h _ (List.getElem_mem hr)

private theorem contourHeights_last_getD (T : IncrementTree) (h : ℕ) :
    (T.contourHeights h).getD ((T.contourHeights h).length - 1) 0 = h := by
  have hne : T.contourHeights h ≠ [] := contourHeights_ne_nil T h
  have hpos : 0 < (T.contourHeights h).length := List.length_pos_of_ne_nil hne
  rw [List.getD_eq_getElem (l := T.contourHeights h) (d := 0)
    (n := (T.contourHeights h).length - 1) (by omega)]
  rw [← List.getLast_eq_getElem hne]
  exact getLast_contourHeights T h hne

private theorem getD_contourHeights_node_zero (T : IncrementTree) :
    (T.contourHeights 0).getD 0 0 = 0 := by
  cases T <;> simp [contourHeights]

private theorem contourHeights_assemble_length_getD (l : List SpineStep) (R : IncrementTree)
    (h : ℕ) :
    ((assemble l R).contourHeights h).getD (exploredHeights l h).length 0 = h + l.length := by
  rw [contourHeights_assemble]
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp only [Nat.sub_self]
  cases R with
  | nil => simp [contourHeights]
  | node ε t s => simp [contourHeights]

private theorem getD_assemble_eq_explored_of_lt (l : List SpineStep) (R : IncrementTree) (h : ℕ)
    {r : ℕ} (hr : r < (exploredHeights l h).length) :
    ((assemble l R).contourHeights h).getD r 0 = (exploredHeights l h).getD r 0 := by
  rw [contourHeights_assemble]
  exact List.getD_append _ _ _ _ hr

private theorem take_min_eq_take (l : List SpineStep) (j : ℕ) :
    l.take j = l.take (min j l.length) := by
  rcases le_total j l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, (List.take_eq_self_iff l).mpr h, (List.take_eq_self_iff l).mpr le_rfl]

private theorem le_getD_contourHeights_assemble_aux (l : List SpineStep) (R : IncrementTree)
    {j r : ℕ} (hj : (exploredHeights (l.take j) 0).length ≤ r)
    (hr : r ≤ (exploredHeights l 0).length) :
    min j l.length ≤ ((assemble l R).contourHeights 0).getD r 0 := by
  let m := min j l.length
  have htake : l.take j = l.take m := take_min_eq_take l j
  rw [htake] at hj
  have hsplit : l = l.take m ++ l.drop m := (List.take_append_drop m l).symm
  have hlen_take : (l.take m).length = m := by
    rw [List.length_take, min_eq_left (min_le_right j l.length)]
  have hsplitH : exploredHeights l 0 =
      exploredHeights (l.take m) 0 ++ exploredHeights (l.drop m) m := by
    conv_lhs => rw [hsplit]
    rw [exploredHeights_append, hlen_take]
    simp
  have hlen_append : (exploredHeights l 0).length =
      (exploredHeights (l.take m) 0).length + (exploredHeights (l.drop m) m).length := by
    rw [hsplitH, List.length_append]
  have hr_le : r ≤ (exploredHeights l 0).length := hr
  by_cases hlast : r = (exploredHeights l 0).length
  · rw [hlast, contourHeights_assemble_length_getD]
    simp
  · have hr_lt : r < (exploredHeights l 0).length := lt_of_le_of_ne hr hlast
    rw [getD_assemble_eq_explored_of_lt l R 0 hr_lt]
    have hlen1 : (exploredHeights (l.take m) 0).length ≤ r := hj
    have hlen2 : r < (exploredHeights (l.take m) 0).length +
        (exploredHeights (l.drop m) m).length := by
      omega
    rw [hsplitH, List.getD_append_right _ _ _ _ hlen1]
    have hrest : r - (exploredHeights (l.take m) 0).length <
        (exploredHeights (l.drop m) m).length := by
      omega
    have hge : m ≤ (exploredHeights (l.drop m) m).getD
        (r - (exploredHeights (l.take m) 0).length) 0 := by
      rw [List.getD_eq_getElem _ _ hrest]
      exact mem_exploredHeights_ge (l.drop m) m _ (List.getElem_mem hrest)
    exact hge

/-- The heights along the contour, up to the first visit of the last vertex of an ancestral line. -/
theorem getD_contourHeights_assemble (l : List SpineStep) (R : IncrementTree) :
    ((assemble l R).contourHeights 0).getD (exploredLabels l 0).length 0 = l.length := by
  rw [← length_exploredHeights_eq l 0 0]
  rw [contourHeights_assemble_length_getD]
  simp

/-- Between the first visits of an ancestor of a vertex `v` and of `v`, the contour does not
go below the ancestor. -/
theorem le_getD_contourHeights_assemble (l : List SpineStep) (R : IncrementTree) {j r : ℕ}
    (hj : (exploredLabels (l.take j) 0).length ≤ r) (hr : r ≤ (exploredLabels l 0).length) :
    min j l.length ≤ ((assemble l R).contourHeights 0).getD r 0 := by
  rw [← length_exploredHeights_eq (l.take j) 0 0] at hj
  rw [← length_exploredHeights_eq l 0 0] at hr
  exact le_getD_contourHeights_assemble_aux l R hj hr

/-! ### Labels at ancestor corners -/

private theorem contourLabels_add (T : IncrementTree) (x d : ℤ) :
    T.contourLabels (x + d) = (T.contourLabels x).map (· + d) := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
      simp only [contourLabels, List.map_cons, List.map_append]
      have h1 : x + d + (ε : ℤ) = (x + (ε : ℤ)) + d := by ring
      rw [h1, iht (x + (ε : ℤ)), ihs x]

private theorem contourLabels_assemble_cons (a : SpineStep) (l : List SpineStep)
    (R : IncrementTree) (x : ℤ) :
    (assemble (a :: l) R).contourLabels x =
      a.before.contourLabels x ++
        ((assemble l R).contourLabels (x + a.incr) ++ a.after.contourLabels x) := by
  rw [contourLabels_assemble, contourLabels_assemble]
  simp only [exploredLabels, unexploredLabels, List.map_cons, List.sum_cons, List.append_assoc]
  congr 1
  simp only [add_assoc]

private theorem getD_contourLabels_of_height_eq (T : IncrementTree) (x : ℤ) (h r : ℕ)
    (hr : r < (T.contourHeights h).length)
    (hh : (T.contourHeights h).getD r 0 = h) :
    (T.contourLabels x).getD r 0 = x := by
  induction T generalizing x h r with
  | nil =>
      have hr0 : r = 0 := by simpa [contourHeights] using hr
      subst hr0
      simp [contourLabels]
  | node ε t s iht ihs =>
      cases r with
      | zero => simp [contourLabels]
      | succ r' =>
          simp only [contourHeights] at hr hh
          rw [List.getD_cons_succ] at hh
          simp only [contourLabels, List.cons_append]
          rw [List.getD_cons_succ]
          have hlen : r' < (contourHeights t (h + 1) ++ contourHeights s h).length := by
            simpa using hr
          by_cases hrt : r' < (contourHeights t (h + 1)).length
          · rw [List.getD_append _ _ _ _ hrt] at hh
            have hge := getD_contourHeights_ge t (h + 1) hrt
            omega
          · have hge_len : (contourHeights t (h + 1)).length ≤ r' := Nat.le_of_not_lt hrt
            rw [List.getD_append_right _ _ _ _ hge_len] at hh
            have hlen_s : r' - (contourHeights t (h + 1)).length < (contourHeights s h).length := by
              rw [List.length_append] at hlen
              omega
            have hlabel_len : (contourLabels t (x + ε)).length =
                (contourHeights t (h + 1)).length := by
              rw [length_contourLabels, length_contourHeights]
            rw [List.getD_append_right _ _ _ _ (by rw [hlabel_len]; exact hge_len)]
            have hidx : r' - (contourLabels t (x + ε)).length =
                r' - (contourHeights t (h + 1)).length := by
              rw [hlabel_len]
            rw [hidx]
            exact ihs x h (r' - (contourHeights t (h + 1)).length) hlen_s hh

private theorem getD_contourLabels_assemble_aux (l : List SpineStep) (R : IncrementTree)
    (x : ℤ) (h : ℕ) {b r : ℕ}
    (hr : r ≤ (exploredLabels l x).length)
    (hb : ((assemble l R).contourHeights h).getD r 0 = b)
    (hmin : ∀ q, r ≤ q → q ≤ (exploredLabels l x).length →
      b ≤ ((assemble l R).contourHeights h).getD q 0) :
    ((assemble l R).contourLabels x).getD r 0 =
      x + ((l.take (b - h)).map fun a => (a.incr : ℤ)).sum := by
  induction l generalizing x h b r with
  | nil =>
      have hr0 : r = 0 := Nat.le_zero.mp hr
      subst hr0
      have hb0 : b = h := by
        have h0 : (R.contourHeights h).getD 0 0 = h := by cases R <;> simp [contourHeights]
        rw [assemble] at hb
        omega
      rw [hb0]
      cases R <;> simp [assemble, contourLabels]
  | cons a l ih =>
      let nB := (a.before.contourHeights h).length
      have hnB : (a.before.contourLabels x).length = nB := by
        dsimp [nB]
        rw [length_contourLabels, length_contourHeights]
      have hnB_pos : 0 < nB := by
        dsimp [nB]
        rw [length_contourHeights]
        omega
      have hconsH := contourHeights_assemble_cons a l R h
      have hconsL := contourLabels_assemble_cons a l R x
      by_cases hlt : r < nB
      · -- corner in `a.before`
        rw [hconsH] at hb hmin
        have hb' : (a.before.contourHeights h).getD r 0 = b := by
          rw [List.getD_append _ _ _ _ hlt] at hb
          exact hb
        have hlast_idx : r ≤ nB - 1 := by omega
        have hque : nB - 1 ≤ (exploredLabels (a :: l) x).length := by
          rw [exploredLabels, List.length_append, hnB]
          omega
        have hmin_apply := hmin (nB - 1) hlast_idx hque
        have hlast_lt : nB - 1 < nB := by omega
        rw [List.getD_append _ _ _ _ hlast_lt] at hmin_apply
        have hlast_val : (a.before.contourHeights h).getD (nB - 1) 0 = h := by
          dsimp [nB]
          exact contourHeights_last_getD a.before h
        have hb_le_h : b ≤ h := by omega
        have hb_ge_h : h ≤ b := by
          have hmem : b ∈ a.before.contourHeights h := by
            rw [← hb']
            rw [List.getD_eq_getElem _ _ (by dsimp [nB] at hlt; exact hlt)]
            exact List.getElem_mem _
          exact mem_contourHeights_ge a.before h b hmem
        have hbh : b = h := le_antisymm hb_le_h hb_ge_h
        have hb'' : (a.before.contourHeights h).getD r 0 = h := hb'.trans hbh
        rw [hconsL, hbh]
        have hltL : r < (a.before.contourLabels x).length := by rw [hnB]; exact hlt
        rw [List.getD_append _ _ _ _ hltL]
        have hlabel := getD_contourLabels_of_height_eq a.before x h r
          (by exact hlt) hb''
        rw [hlabel]
        simp
      · -- corner in the rest
        have hr_ge : nB ≤ r := Nat.le_of_not_lt hlt
        let r' := r - nB
        have hr_eq : r = nB + r' := by omega
        have hr'_le : r' ≤ (exploredLabels l (x + a.incr)).length := by
          have := hr
          rw [exploredLabels] at this
          rw [List.length_append, hnB] at this
          dsimp [r']
          omega
        have hr'_len : r' < ((assemble l R).contourHeights (h + 1)).length := by
          have h1 : r' ≤ (exploredHeights l (h + 1)).length := by
            rw [length_exploredHeights_eq]
            exact hr'_le
          exact lt_of_le_of_lt h1 (exploredHeights_length_lt_assemble l R (h + 1))
        have hb' : ((assemble l R).contourHeights (h + 1)).getD r' 0 = b := by
          rw [hr_eq, hconsH] at hb
          rw [List.getD_append_right _ _ _ _ (by omega)] at hb
          have hsub : nB + r' - nB = r' := by omega
          rw [hsub] at hb
          rw [List.getD_append _ _ _ _ hr'_len] at hb
          exact hb
        have hmin' : ∀ q', r' ≤ q' → q' ≤ (exploredLabels l (x + a.incr)).length →
            b ≤ ((assemble l R).contourHeights (h + 1)).getD q' 0 := by
          intro q' hq' hqle
          have hq_lt : q' < ((assemble l R).contourHeights (h + 1)).length := by
            have h1 : q' ≤ (exploredHeights l (h + 1)).length := by
              rw [length_exploredHeights_eq]
              exact hqle
            exact lt_of_le_of_lt h1 (exploredHeights_length_lt_assemble l R (h + 1))
          have hq := hmin (nB + q') (by omega) (by
            rw [exploredLabels, List.length_append, hnB]; omega)
          rw [hconsH] at hq
          rw [List.getD_append_right _ _ _ _ (by omega)] at hq
          have hsub : nB + q' - nB = q' := by omega
          rw [hsub] at hq
          rw [List.getD_append _ _ _ _ hq_lt] at hq
          exact hq
        have ih' := ih (x + a.incr) (h + 1) (b := b) (r := r') hr'_le hb' hmin'
        rw [hr_eq, hconsL]
        rw [List.getD_append_right _ _ _ _ (by omega)]
        have hsub : nB + r' - (a.before.contourLabels x).length = r' := by rw [hnB]; omega
        rw [hsub]
        have hlabel_len : ((assemble l R).contourLabels (x + a.incr)).length =
            ((assemble l R).contourHeights (h + 1)).length := by
          rw [length_contourLabels, length_contourHeights]
        rw [List.getD_append _ _ _ _ ?_]
        · rw [ih']
          have hb_ge : h + 1 ≤ b := by
            rw [← hb']
            exact getD_contourHeights_ge (assemble l R) (h + 1) hr'_len
          have htake : (a :: l).take (b - h) = a :: l.take (b - (h + 1)) := by
            have hbh : b - h = (b - (h + 1)) + 1 := by omega
            rw [hbh, List.take_succ_cons]
          rw [htake, List.map_cons, List.sum_cons, add_assoc]
        · rw [hlabel_len]
          exact hr'_len

/-- If the contour does not go below the height `b` between a corner of height `b` and the first
visit of a vertex `v`, then this corner is one of the ancestor of `v` of height `b`: its label is
the label of this ancestor. -/
theorem getD_contourLabels_assemble (l : List SpineStep) (R : IncrementTree) {b r : ℕ}
    (hr : r ≤ (exploredLabels l 0).length)
    (hb : ((assemble l R).contourHeights 0).getD r 0 = b)
    (hmin : ∀ q, r ≤ q → q ≤ (exploredLabels l 0).length →
      b ≤ ((assemble l R).contourHeights 0).getD q 0) :
    ((assemble l R).contourLabels 0).getD r 0 = ((l.take b).map fun a => (a.incr : ℤ)).sum := by
  have h := getD_contourLabels_assemble_aux l R 0 0 hr hb hmin
  simpa using h

/-! ### Counting first visits along the contour -/

private theorem getD_contourHeights_node_t (ε : SignType) (t s : IncrementTree) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * t.numNodes + 1) :
    (contourHeights (BinaryTree.node ε t s) 0).getD i 0 =
      (contourHeights t 0).getD (i - 1) 0 + 1 := by
  rw [contourHeights]
  have hi_eq : i = (i - 1) + 1 := by omega
  have hstep : (0 :: (contourHeights t (0 + 1) ++ contourHeights s 0)).getD i 0 =
      (contourHeights t (0 + 1) ++ contourHeights s 0).getD (i - 1) 0 := by
    conv_lhs => rw [hi_eq]
    rw [List.getD_cons_succ]
  rw [hstep, zero_add]
  have hlt : i - 1 < (contourHeights t 1).length := by
    rw [length_contourHeights]
    omega
  rw [List.getD_append _ _ _ _ hlt]
  rw [contourHeights_add t 0 1]
  have hlt' : i - 1 < ((contourHeights t 0).map (· + 1)).length := by
    simp only [List.length_map, length_contourHeights]
    omega
  rw [List.getD_eq_getElem (l := (contourHeights t 0).map (· + 1)) (d := 0)
    (n := i - 1) hlt']
  rw [List.getElem_map]
  have hlt0 : i - 1 < (contourHeights t 0).length := by
    rw [length_contourHeights]
    omega
  rw [← List.getD_eq_getElem (l := contourHeights t 0) (d := 0) (n := i - 1) hlt0]

private theorem getD_contourHeights_node_s (ε : SignType) (t s : IncrementTree) {i : ℕ}
    (hi1 : 2 * t.numNodes + 2 ≤ i)
    (_hi2 : i ≤ 2 * (t.numNodes + s.numNodes + 1)) :
    (contourHeights (BinaryTree.node ε t s) 0).getD i 0 =
      (contourHeights s 0).getD (i - (2 * t.numNodes + 2)) 0 := by
  rw [contourHeights]
  have hi_eq : i = (i - 1) + 1 := by omega
  have hstep : (0 :: (contourHeights t (0 + 1) ++ contourHeights s 0)).getD i 0 =
      (contourHeights t (0 + 1) ++ contourHeights s 0).getD (i - 1) 0 := by
    conv_lhs => rw [hi_eq]
    rw [List.getD_cons_succ]
  rw [hstep, zero_add]
  have hlen_t : (contourHeights t 1).length = 2 * t.numNodes + 1 := by
    rw [length_contourHeights]
  have hle : (contourHeights t 1).length ≤ i - 1 := by omega
  rw [List.getD_append_right _ _ _ _ hle]
  have hidx : i - 1 - (contourHeights t 1).length = i - (2 * t.numNodes + 2) := by
    rw [length_contourHeights]
    omega
  rw [hidx]

private theorem getD_contourHeights_last_zero (T : IncrementTree) :
    (T.contourHeights 0).getD (2 * T.numNodes) 0 = 0 := by
  have hlen : (T.contourHeights 0).length = 2 * T.numNodes + 1 := length_contourHeights T 0
  have h := contourHeights_last_getD T 0
  simpa [hlen] using h

private theorem contourHeights_step (T : IncrementTree) {q : ℕ}
    (hq : q + 1 < (T.contourHeights 0).length) :
    (T.contourHeights 0).getD (q + 1) 0 = (T.contourHeights 0).getD q 0 + 1 ∨
      (T.contourHeights 0).getD q 0 = (T.contourHeights 0).getD (q + 1) 0 + 1 := by
  induction T generalizing q with
  | nil =>
      simp [contourHeights] at hq
  | node ε t s iht ihs =>
      by_cases hq0 : q = 0
      · subst q
        left
        rw [getD_contourHeights_node_t ε t s (i := 1) (by omega) (by omega),
          getD_contourHeights_node_zero t, getD_contourHeights_node_zero (BinaryTree.node ε t s)]
      · have hq_pos : 1 ≤ q := by omega
        by_cases hqt : q + 1 ≤ 2 * t.numNodes + 1
        · have h1 : (contourHeights (BinaryTree.node ε t s) 0).getD q 0 =
              (contourHeights t 0).getD (q - 1) 0 + 1 :=
            getD_contourHeights_node_t ε t s hq_pos (by omega)
          have h2 : (contourHeights (BinaryTree.node ε t s) 0).getD (q + 1) 0 =
              (contourHeights t 0).getD q 0 + 1 := by
            have := getD_contourHeights_node_t ε t s (i := q + 1) (by omega) hqt
            simpa using this
          have hstep_t := iht (q := q - 1) (by
            rw [length_contourHeights]
            omega)
          have hq_eq1 : q - 1 + 1 = q := by omega
          rw [hq_eq1] at hstep_t
          rcases hstep_t with hup | hdown
          · left
            rw [h1, h2, hup]
          · right
            rw [h1, h2, hdown]
        · by_cases hq_eq : q = 2 * t.numNodes + 1
          · right
            have hleft := getD_contourHeights_node_t ε t s
              (i := 2 * t.numNodes + 1) (by omega) (by omega)
            have hleftval : (contourHeights t 0).getD (2 * t.numNodes + 1 - 1) 0 = 0 := by
              simpa using getD_contourHeights_last_zero t
            have hright := getD_contourHeights_node_s ε t s
              (i := 2 * t.numNodes + 2) (by omega) (by omega)
            have hrightval : (contourHeights s 0).getD
                (2 * t.numNodes + 2 - (2 * t.numNodes + 2)) 0 = 0 := by
              simpa using getD_contourHeights_node_zero s
            have hq_le : q + 1 ≤ 2 * (t.numNodes + s.numNodes + 1) := by
              have hlenT := hq
              rw [length_contourHeights, BinaryTree.numNodes] at hlenT
              omega
            rw [hq_eq, getD_contourHeights_node_t ε t s (i := 2 * t.numNodes + 1)
              (by omega) (by omega), hleftval,
              getD_contourHeights_node_s ε t s (i := 2 * t.numNodes + 2) (by omega) (by omega),
              hrightval]
          · have hq_shift : 2 * t.numNodes + 2 ≤ q := by omega
            have hq_le : q + 1 ≤ 2 * (t.numNodes + s.numNodes + 1) := by
              have hlenT := hq
              rw [length_contourHeights, BinaryTree.numNodes] at hlenT
              omega
            have hq'_lt : q - (2 * t.numNodes + 2) + 1 < (contourHeights s 0).length := by
              rw [length_contourHeights s 0]
              have hlenT := hq
              rw [length_contourHeights (BinaryTree.node ε t s) 0, BinaryTree.numNodes] at hlenT
              omega
            have h1 : (contourHeights (BinaryTree.node ε t s) 0).getD q 0 =
                (contourHeights s 0).getD (q - (2 * t.numNodes + 2)) 0 :=
              getD_contourHeights_node_s ε t s (i := q) hq_shift (by omega)
            have h2 : (contourHeights (BinaryTree.node ε t s) 0).getD (q + 1) 0 =
                (contourHeights s 0).getD (q - (2 * t.numNodes + 2) + 1) 0 := by
              have := getD_contourHeights_node_s ε t s (i := q + 1) (by omega) (by omega)
              have hsub : q + 1 - (2 * t.numNodes + 2) = q - (2 * t.numNodes + 2) + 1 := by omega
              rw [hsub] at this
              exact this
            have hstep_s := ihs (q := q - (2 * t.numNodes + 2)) hq'_lt
            rcases hstep_s with hup | hdown
            · left
              rw [h1, h2, hup]
            · right
              rw [h1, h2, hdown]

private def upCount (H : List ℕ) (p p' : ℕ) : ℕ :=
  ((Finset.Ico p p').filter fun q => H.getD (q + 1) 0 = H.getD q 0 + 1).card

private theorem getD_le_add_sub (H : List ℕ) (p p' : ℕ) (hpp : p ≤ p')
    (hp' : p' < H.length)
    (hstep : ∀ q, p ≤ q → q < p' →
      H.getD (q + 1) 0 = H.getD q 0 + 1 ∨ H.getD q 0 = H.getD (q + 1) 0 + 1) :
    H.getD p 0 ≤ (p' - p) + H.getD p' 0 := by
  induction p' with
  | zero =>
      have hp0 : p = 0 := Nat.le_zero.mp hpp
      subst p
      simp
  | succ p' ih =>
      by_cases hp : p ≤ p'
      · have hIH := ih hp (by omega) (fun q hq1 hq2 => hstep q hq1 (by omega))
        rcases hstep p' hp (by omega) with hup | hdown
        · omega
        · omega
      · have hp_eq : p = p' + 1 := by omega
        subst p
        simp

private theorem two_mul_upCount_eq (H : List ℕ) (p p' : ℕ) (hpp : p ≤ p')
    (hp' : p' < H.length)
    (hstep : ∀ q, p ≤ q → q < p' →
      H.getD (q + 1) 0 = H.getD q 0 + 1 ∨ H.getD q 0 = H.getD (q + 1) 0 + 1) :
    2 * upCount H p p' = (p' - p) + H.getD p' 0 - H.getD p 0 := by
  induction p' with
  | zero =>
      have hp0 : p = 0 := Nat.le_zero.mp hpp
      subst p
      simp [upCount]
  | succ p' ih =>
      by_cases hp : p ≤ p'
      · have hIco : Finset.Ico p (p' + 1) = insert p' (Finset.Ico p p') := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnotmem : p' ∉ Finset.Ico p p' := by
          simp only [Finset.mem_Ico]
          omega
        have hIH := ih hp (by omega) (fun q hq1 hq2 => hstep q hq1 (by omega))
        have hle : H.getD p 0 ≤ (p' - p) + H.getD p' 0 :=
          getD_le_add_sub H p p' hp (by omega) (fun q hq1 hq2 => hstep q hq1 (by omega))
        simp only [upCount] at hIH ⊢
        rw [hIco, Finset.filter_insert]
        rcases hstep p' hp (by omega) with hup | hdown
        · rw [ite_eq_left hup]
          rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_filter, Finset.mem_Ico]
            omega)]
          omega
        · have hneg : ¬ (H.getD (p' + 1) 0 = H.getD p' 0 + 1) := by omega
          rw [ite_eq_right hneg]
          omega
      · have hp_eq : p = p' + 1 := by omega
        subst p
        simp [upCount]

private theorem length_exploredLabels_eq (l : List SpineStep) (x y : ℤ) :
    (exploredLabels l x).length = (exploredLabels l y).length := by
  induction l generalizing x y with
  | nil => simp [exploredLabels]
  | cons a l ih =>
      simp only [exploredLabels, List.length_append, length_contourLabels]
      rw [ih]

private theorem eq_nil_of_length_exploredLabels_eq_zero {l : List SpineStep} {x : ℤ}
    (h : (exploredLabels l x).length = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l' =>
      simp only [exploredLabels, List.length_append, length_contourLabels] at h
      omega

private theorem exists_witness_of_upstep (T : IncrementTree) {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * T.numNodes)
    (hup : (T.contourHeights 0).getD q 0 = (T.contourHeights 0).getD (q - 1) 0 + 1) :
    ∃ u : List SpineStep × IncrementTree,
      assemble u.1 u.2 = T ∧ (exploredLabels u.1 0).length = q := by
  induction T generalizing q with
  | nil =>
      simp [BinaryTree.numNodes] at hq2
      omega
  | node ε t s iht ihs =>
      by_cases hq : q = 1
      · subst q
        refine ⟨([⟨.nil, ε, s⟩], t), ?_, ?_⟩
        · simp [assemble, join]
        · simp [exploredLabels, contourLabels]
      · have hq_ge2 : 2 ≤ q := by omega
        by_cases hqt : q ≤ 2 * t.numNodes + 1
        · have hup_t : (contourHeights t 0).getD (q - 1) 0 =
              (contourHeights t 0).getD (q - 2) 0 + 1 := by
            have h1 := getD_contourHeights_node_t ε t s (i := q) (by omega) (by omega)
            have h2 := getD_contourHeights_node_t ε t s (i := q - 1) (by omega) (by omega)
            have hqsub : q - 1 - 1 = q - 2 := by omega
            rw [hqsub] at h2
            rw [h1] at hup
            rw [h2] at hup
            omega
          have hq_t2 : q - 1 ≤ 2 * t.numNodes := by omega
          obtain ⟨u', hu'1, hu'2⟩ := iht (q := q - 1) (by omega) hq_t2 hup_t
          rcases u' with ⟨l', R'⟩
          dsimp only at hu'1 hu'2
          refine ⟨(⟨.nil, ε, s⟩ :: l', R'), ?_, ?_⟩
          · simp only [assemble, join]
            rw [hu'1]
          · simp only [exploredLabels, List.length_append, length_contourLabels,
              BinaryTree.numNodes]
            have hlen_eq : (exploredLabels l' (0 + (ε : ℤ))).length =
                (exploredLabels l' 0).length := length_exploredLabels_eq l' _ _
            rw [hlen_eq]
            omega
        · have hq_ge_s : 2 * t.numNodes + 2 ≤ q := by omega
          have hq_case : q ≠ 2 * t.numNodes + 2 := by
            intro hqeq
            rw [hqeq] at hup
            have hsub : 2 * t.numNodes + 2 - 1 = 2 * t.numNodes + 1 := by omega
            rw [hsub, getD_contourHeights_node_t ε t s (i := 2 * t.numNodes + 1)
              (by omega) (by omega)] at hup
            have hleftval : (contourHeights t 0).getD (2 * t.numNodes + 1 - 1) 0 = 0 := by
              simpa using getD_contourHeights_last_zero t
            rw [hleftval, getD_contourHeights_node_s ε t s (i := 2 * t.numNodes + 2)
              (by omega) (by omega)] at hup
            have hrightval : (contourHeights s 0).getD
                (2 * t.numNodes + 2 - (2 * t.numNodes + 2)) 0 = 0 := by
              simpa using getD_contourHeights_node_zero s
            rw [hrightval] at hup
            omega
          have hq_ge_s2 : 2 * t.numNodes + 3 ≤ q := by omega
          let qs := q - (2 * t.numNodes + 2)
          have hqs1 : 1 ≤ qs := by dsimp [qs]; omega
          have hqs2 : qs ≤ 2 * s.numNodes := by
            have hq2' := hq2
            simp only [BinaryTree.numNodes] at hq2'
            dsimp [qs]
            omega
          have hup_s : (contourHeights s 0).getD qs 0 =
              (contourHeights s 0).getD (qs - 1) 0 + 1 := by
            have h1 := getD_contourHeights_node_s ε t s (i := q) (by omega) (by omega)
            have h2 := getD_contourHeights_node_s ε t s (i := q - 1) (by omega) (by omega)
            have hsub1 : q - (2 * t.numNodes + 2) = qs := rfl
            have hsub2 : q - 1 - (2 * t.numNodes + 2) = qs - 1 := by dsimp [qs]; omega
            rw [hsub1] at h1
            rw [hsub2] at h2
            rw [h1] at hup
            rw [h2] at hup
            omega
          obtain ⟨u', hu'1, hu'2⟩ := ihs (q := qs) hqs1 hqs2 hup_s
          rcases u' with ⟨l', R'⟩
          dsimp only at hu'1 hu'2
          have hne : l' ≠ [] := by
            intro hnil
            rw [hnil] at hu'2
            simp [exploredLabels] at hu'2
            omega
          cases hcases : l' with
          | nil => exact absurd hcases hne
          | cons a' rest =>
              rw [hcases] at hu'1 hu'2
              refine ⟨(⟨BinaryTree.node ε t a'.before, a'.incr, a'.after⟩ :: rest, R'), ?_, ?_⟩
              · change BinaryTree.node ε t (assemble (a' :: rest) R') = BinaryTree.node ε t s
                rw [hu'1]
              · simp only [exploredLabels, List.length_append, length_contourLabels,
                  BinaryTree.numNodes]
                simp only [exploredLabels, List.length_append, length_contourLabels] at hu'2
                dsimp [qs] at hu'2
                omega

open scoped Classical in
/-- **Each up-step of the contour discovers a vertex.** If the height at time `p` is at most `h`,
then at least `(p' - p - h) / 2` vertices are first visited after `p` and at most at `p'`. -/
theorem sub_le_tsum_assemble_eq (T : IncrementTree) {p p' h : ℕ} (hpp : p ≤ p')
    (hp' : p' ≤ 2 * T.numNodes)
    (hh : (T.contourHeights 0).getD p 0 ≤ h) :
    ((p' - p - h : ℕ) : ℝ≥0∞) ≤ 2 * ∑' u : List SpineStep × IncrementTree,
      if assemble u.1 u.2 = T ∧ p < (exploredLabels u.1 0).length ∧
          (exploredLabels u.1 0).length ≤ p' then 1 else 0 := by
  classical
  set H := T.contourHeights 0 with hH
  let S : Finset ℕ := (Finset.Ico p p').filter fun q => H.getD (q + 1) 0 = H.getD q 0 + 1
  have hHlen : H.length = 2 * T.numNodes + 1 := length_contourHeights T 0
  have hp'_lt : p' < H.length := by omega
  have hcard : 2 * S.card = (p' - p) + H.getD p' 0 - H.getD p 0 := by
    dsimp [S]
    exact two_mul_upCount_eq H p p' hpp hp'_lt (fun q hq1 hq2 => by
      apply contourHeights_step T
      rw [← hH]
      omega)
  have hle_card : p' - p - h ≤ 2 * S.card := by
    have hpp' : 0 ≤ H.getD p' 0 := Nat.zero_le _
    omega
  let f : ℕ → List SpineStep × IncrementTree := fun q =>
    if hq : q ∈ S then
      Classical.choose (exists_witness_of_upstep T (q := q + 1) (by
        simp only [S, Finset.mem_filter, Finset.mem_Ico] at hq
        omega) (by
        simp only [S, Finset.mem_filter, Finset.mem_Ico] at hq
        omega) (by
        simp only [S, Finset.mem_filter, Finset.mem_Ico] at hq
        have hqeq : H.getD (q + 1) 0 = H.getD q 0 + 1 := hq.2
        have hsub : q + 1 - 1 = q := by omega
        rw [hsub]
        exact hqeq))
    else ([], .nil)
  have hf_spec {q : ℕ} (hq : q ∈ S) :
      assemble (f q).1 (f q).2 = T ∧ (exploredLabels (f q).1 0).length = q + 1 := by
    dsimp [f]
    rw [dite_eq_left hq]
    exact Classical.choose_spec (exists_witness_of_upstep T (q := q + 1) (by
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hq
      omega) (by
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hq
      omega) (by
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hq
      have hqeq : H.getD (q + 1) 0 = H.getD q 0 + 1 := hq.2
      have hsub : q + 1 - 1 = q := by omega
      rw [hsub]
      exact hqeq))
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro q1 hq1 q2 hq2 hfeq
    have h1 := (hf_spec hq1).2
    have h2 := (hf_spec hq2).2
    rw [hfeq] at h1
    omega
  let Sim : Finset (List SpineStep × IncrementTree) := S.image f
  have hSim_card : Sim.card = S.card := Finset.card_image_of_injOn hinj
  have hsum : (S.card : ℝ≥0∞) =
      ∑ u ∈ Sim, (if assemble u.1 u.2 = T ∧ p < (exploredLabels u.1 0).length ∧
          (exploredLabels u.1 0).length ≤ p' then (1 : ℝ≥0∞) else 0) := by
    rw [← hSim_card]
    have hconst : ∑ u ∈ Sim, (if assemble u.1 u.2 = T ∧ p < (exploredLabels u.1 0).length ∧
          (exploredLabels u.1 0).length ≤ p' then (1 : ℝ≥0∞) else 0) =
        ∑ _u ∈ Sim, (1 : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      have hspec := hf_spec hq
      have hqIco : q ∈ Finset.Ico p p' := (Finset.mem_filter.mp hq).1
      rw [Finset.mem_Ico] at hqIco
      have hcond : assemble (f q).1 (f q).2 = T ∧ p < (exploredLabels (f q).1 0).length ∧
          (exploredLabels (f q).1 0).length ≤ p' := by
        rw [hspec.1, hspec.2]
        exact ⟨rfl, by omega, by omega⟩
      rw [ite_eq_left hcond]
    rw [hconst]
    simp
  have hle_tsum : (S.card : ℝ≥0∞) ≤
      ∑' u : List SpineStep × IncrementTree,
        if assemble u.1 u.2 = T ∧ p < (exploredLabels u.1 0).length ∧
            (exploredLabels u.1 0).length ≤ p' then 1 else 0 := by
    calc (S.card : ℝ≥0∞)
        = ∑ u ∈ Sim, (if assemble u.1 u.2 = T ∧ p < (exploredLabels u.1 0).length ∧
            (exploredLabels u.1 0).length ≤ p' then (1 : ℝ≥0∞) else 0) := hsum
      _ ≤ _ := ENNReal.sum_le_tsum Sim
  calc ((p' - p - h : ℕ) : ℝ≥0∞)
      ≤ (2 * S.card : ℕ) := by exact_mod_cast hle_card
    _ = 2 * (S.card : ℝ≥0∞) := by push_cast; rfl
    _ ≤ 2 * _ := by gcongr

/-! ### Witnesses of a common increase time -/

private theorem take_add (l : List SpineStep) (a b : ℕ) :
    l.take (a + b) = l.take a ++ (l.drop a).take b := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
      cases l with
      | nil => simp
      | cons x xs =>
          simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
          rw [ih xs]

private theorem assemble_append (l₁ l₂ : List SpineStep) (R : IncrementTree) :
    assemble (l₁ ++ l₂) R = assemble l₁ (assemble l₂ R) := by
  induction l₁ with
  | nil => simp [assemble]
  | cons a l₁ ih =>
      simp only [List.cons_append, assemble]
      rw [ih]

private theorem exploredLabels_append (l₁ l₂ : List SpineStep) (x : ℤ) :
    exploredLabels (l₁ ++ l₂) x =
      exploredLabels l₁ x ++
        exploredLabels l₂ (x + (l₁.map fun a => (a.incr : ℤ)).sum) := by
  induction l₁ generalizing x with
  | nil => simp [exploredLabels]
  | cons a l₁ ih =>
      simp only [List.cons_append, exploredLabels, List.append_assoc]
      rw [ih (x + a.incr)]
      congr 1
      simp only [List.map_cons, List.sum_cons, add_assoc]

private theorem exploredLabels_add (l : List SpineStep) (x d : ℤ) :
    exploredLabels l (x + d) = (exploredLabels l x).map (· + d) := by
  induction l generalizing x with
  | nil => simp [exploredLabels]
  | cons a l ih =>
      simp only [exploredLabels, contourLabels_add, List.map_append]
      have hcomm : (x + d) + (a.incr : ℤ) = (x + (a.incr : ℤ)) + d := by ring
      rw [hcomm, ih (x + a.incr)]

private theorem exploredLabels_take_prefix (l : List SpineStep) (j : ℕ) (x : ℤ) :
    ∃ rest, exploredLabels l x = exploredLabels (l.take j) x ++ rest := by
  induction l generalizing j x with
  | nil => exact ⟨[], by simp [exploredLabels]⟩
  | cons a l ih =>
      cases j with
      | zero => exact ⟨exploredLabels (a :: l) x, by simp [exploredLabels]⟩
      | succ j =>
          simp only [List.take_succ_cons, exploredLabels]
          obtain ⟨rest, hrest⟩ := ih j (x + a.incr)
          refine ⟨rest, ?_⟩
          rw [hrest, List.append_assoc]

private theorem length_exploredLabels_take_le (l : List SpineStep) (j : ℕ) (x : ℤ) :
    (exploredLabels (l.take j) x).length ≤ (exploredLabels l x).length := by
  obtain ⟨rest, hrest⟩ := exploredLabels_take_prefix l j x
  rw [hrest, List.length_append]
  exact Nat.le_add_right _ _

private theorem exploredLabels_length_lt_assemble (l : List SpineStep) (R : IncrementTree)
    (x : ℤ) :
    (exploredLabels l x).length < ((assemble l R).contourLabels x).length := by
  rw [← length_exploredHeights_eq l 0 x]
  rw [show ((assemble l R).contourLabels x).length = ((assemble l R).contourHeights 0).length by
    rw [length_contourLabels, length_contourHeights]]
  exact exploredHeights_length_lt_assemble l R 0

private theorem take_one_contourLabels_append (T : IncrementTree) (z : ℤ) (u : List ℤ) :
    (T.contourLabels z ++ u).take 1 = [z] := by
  cases T <;> simp [contourLabels]

private theorem take_contourLabels_assemble (l : List SpineStep) (R : IncrementTree) (x : ℤ) :
    ((assemble l R).contourLabels x).take ((exploredLabels l x).length + 1) =
      exploredLabels l x ++ [x + (l.map fun a => (a.incr : ℤ)).sum] := by
  rw [contourLabels_assemble, List.take_append]
  rw [(List.take_eq_self_iff (exploredLabels l x)).mpr (Nat.le_succ _), Nat.add_sub_cancel_left]
  rw [take_one_contourLabels_append]

private theorem exploredLabels_take_add_length (l : List SpineStep) (a b : ℕ) (x : ℤ) :
    (exploredLabels (l.take (a + b)) x).length =
      (exploredLabels (l.take a) x).length + (exploredLabels ((l.drop a).take b) 0).length := by
  rw [take_add l a b, exploredLabels_append, List.length_append]
  congr 1
  exact length_exploredLabels_eq _ _ _

private theorem getD_eq_of_take {α : Type*} (d : α) (L M : List α) {n t : ℕ}
    (htake : L.take n = M) (ht : t < n) :
    L.getD t d = M.getD t d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have h1 : L[t]? = (L.take n)[t]? := by
    rw [List.getElem?_take, ite_eq_left ht]
  rw [h1, htake]

private theorem getD_contourLabels_assemble_prefix (l : List SpineStep) (R : IncrementTree)
    (x : ℤ) {t : ℕ} (ht : t ≤ (exploredLabels l x).length) :
    ((assemble l R).contourLabels x).getD t 0 =
      (exploredLabels l x ++ [x + (l.map fun a => (a.incr : ℤ)).sum]).getD t 0 := by
  have htake := take_contourLabels_assemble l R x
  exact getD_eq_of_take (0 : ℤ) ((assemble l R).contourLabels x)
    (exploredLabels l x ++ [x + (l.map fun a => (a.incr : ℤ)).sum]) htake (by omega)

private theorem prefixSum_sub (l : List SpineStep) {a b : ℕ} (hab : a ≤ b) (_hb : b ≤ l.length) :
    (((l.drop a).take (b - a)).map fun s => (s.incr : ℤ)).sum =
      ((l.take b).map fun s => (s.incr : ℤ)).sum -
        ((l.take a).map fun s => (s.incr : ℤ)).sum := by
  have htake : l.take b = l.take a ++ (l.drop a).take (b - a) := by
    rw [← take_add l a (b - a)]
    congr 1
    omega
  rw [htake, List.map_append, List.sum_append]
  omega

private theorem safeLine_of_getD (l : List SpineStep) (x : ℤ) (R : IncrementTree)
    (h : ∀ t, t ≤ (exploredLabels l x).length →
      0 < ((assemble l R).contourLabels x).getD t 0) :
    SafeLine l x := by
  rw [safeLine_iff l x R]
  intro y hy
  have htake := take_contourLabels_assemble l R x
  rw [htake] at hy
  obtain ⟨t, ht, hty⟩ := List.mem_iff_getElem.mp hy
  have ht_le : t ≤ (exploredLabels l x).length := by
    simp at ht
    omega
  have hgetD : ((assemble l R).contourLabels x).getD t 0 =
      (exploredLabels l x ++ [x + (l.map fun a => (a.incr : ℤ)).sum]).getD t 0 :=
    getD_eq_of_take (0 : ℤ) _ _ htake (by omega)
  rw [← hty, ← List.getD_eq_getElem _ _ ht, ← hgetD]
  exact h t ht_le

private theorem getD_map_add_succ (L : List ℤ) (d : ℤ) {t : ℕ} (ht : t < L.length) :
    (L.map (· + d)).getD t 0 = L.getD t 0 + d := by
  have ht' : t < (L.map (· + d)).length := by simpa using ht
  rw [List.getD_eq_getElem _ _ ht', List.getElem_map, ← List.getD_eq_getElem _ _ ht]

private theorem getD_contourLabels_assemble_append (l₁ l₂ : List SpineStep)
    (R : IncrementTree) (x : ℤ) {t : ℕ}
    (ht : t < ((assemble l₂ R).contourLabels
      (x + (l₁.map fun a => (a.incr : ℤ)).sum)).length) :
    ((assemble (l₁ ++ l₂) R).contourLabels x).getD ((exploredLabels l₁ x).length + t) 0 =
      ((assemble l₂ R).contourLabels (x + (l₁.map fun a => (a.incr : ℤ)).sum)).getD t 0 := by
  rw [assemble_append, contourLabels_assemble]
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _)]
  rw [Nat.add_sub_cancel_left]
  exact List.getD_append _ _ _ _ ht

private theorem getD_contourLabels_assemble_block (l : List SpineStep) (R : IncrementTree)
    (a b : ℕ) {t : ℕ} (ht : t ≤ (exploredLabels ((l.drop a).take b) 0).length) :
    ((assemble l R).contourLabels 0).getD ((exploredLabels (l.take a) 0).length + t) 0 =
      (exploredLabels ((l.drop a).take b) ((l.take a).map fun s => (s.incr : ℤ)).sum ++
        [((l.take a).map fun s => (s.incr : ℤ)).sum +
          (((l.drop a).take b).map fun s => (s.incr : ℤ)).sum]).getD t 0 := by
  let l₁ := l.take a
  let l₂ := l.drop a
  let l₃ := l₂.take b
  let l₄ := l₂.drop b
  let S := (l₁.map fun s => (s.incr : ℤ)).sum
  have hl : l = l₁ ++ l₂ := (List.take_append_drop a l).symm
  have hl₂ : l₂ = l₃ ++ l₄ := (List.take_append_drop b l₂).symm
  have hlen₂ : t < ((assemble l₂ R).contourLabels (0 + S)).length := by
    have hle : t ≤ (exploredLabels l₂ (0 + S)).length := by
      have h2 := length_exploredLabels_take_le l₂ b (0 + S)
      have h3 : (exploredLabels l₃ (0 + S)).length = (exploredLabels l₃ 0).length :=
        length_exploredLabels_eq l₃ (0 + S) 0
      dsimp [l₂, l₃] at h2 h3 ⊢
      omega
    have hlt := exploredLabels_length_lt_assemble l₂ R (0 + S)
    omega
  have hassem : assemble l R = assemble (l₁ ++ l₂) R := by rw [hl]
  rw [hassem]
  rw [getD_contourLabels_assemble_append l₁ l₂ R 0 hlen₂]
  have hS : (0 + S) = S := zero_add S
  rw [hS]
  have hassemble₂ : assemble l₂ R = assemble l₃ (assemble l₄ R) := by
    rw [hl₂, assemble_append]
  rw [hassemble₂]
  have htake := take_contourLabels_assemble l₃ (assemble l₄ R) S
  have hlen_take : t < (exploredLabels l₃ S).length + 1 := by
    have hle : (exploredLabels l₃ S).length = (exploredLabels l₃ 0).length :=
      length_exploredLabels_eq l₃ S 0
    dsimp [l₂, l₃] at ht hle ⊢
    omega
  rw [getD_eq_of_take (0 : ℤ) _ _ htake hlen_take]

private theorem witness_condition {T : IncrementTree} {i i' p p' h k m c : ℕ} {Y : ℤ}
    (hk : 1 ≤ k) (hip : i ≤ p) (_hpp : p ≤ p') (hpi : p' ≤ i')
    (hY : ∀ r, i ≤ r → r ≤ i' → Y ≤ (T.contourLabels 0).getD r 0)
    (hc : ∀ r, i ≤ r → r ≤ i' → (T.contourHeights 0).getD r 0 ≤ (T.contourHeights 0).getD i 0 →
      (T.contourLabels 0).getD r 0 ≤ Y + c)
    (hlow : ∀ r, p ≤ r → r ≤ p' → (T.contourHeights 0).getD i 0 + k + m ≤
      (T.contourHeights 0).getD r 0)
    (hhigh : ∀ r, p ≤ r → r ≤ p' → (T.contourHeights 0).getD r 0 ≤ h)
    {l : List SpineStep} {R : IncrementTree}
    (hassemble : assemble l R = T)
    (hp_lt : p < (exploredLabels l 0).length)
    (hle : (exploredLabels l 0).length ≤ p') :
    (exploredLabels l 0).length ≤ i' ∧ l.length ≤ h ∧
      ((∃ j, j * k + m ≤ l.length ∧ SafeLine ((l.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
        Oscillates k c l) := by
  subst T
  have hτ_le : (exploredLabels l 0).length ≤ i' := le_trans hle hpi
  have hH_τ : ((assemble l R).contourHeights 0).getD (exploredLabels l 0).length 0 =
      l.length := getD_contourHeights_assemble l R
  have hℓ_le_h : l.length ≤ h := by
    rw [← hH_τ]
    exact hhigh _ (le_of_lt hp_lt) hle
  have hHlow : ((assemble l R).contourHeights 0).getD i 0 + k + m ≤ l.length := by
    rw [← hH_τ]
    exact hlow _ (le_of_lt hp_lt) hle
  refine ⟨hτ_le, hℓ_le_h, ?_⟩
  by_cases hosc : Oscillates k c l
  · exact Or.inr hosc
  · left
    have hne : (Finset.Icc i (exploredLabels l 0).length).Nonempty := by
      refine ⟨i, ?_⟩
      rw [Finset.mem_Icc]
      exact ⟨le_rfl, le_trans hip (le_of_lt hp_lt)⟩
    obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := Finset.exists_min_image
      (Finset.Icc i (exploredLabels l 0).length)
      (fun r => ((assemble l R).contourHeights 0).getD r 0) hne
    rw [Finset.mem_Icc] at hr₀_mem
    obtain ⟨hr₀_i, hr₀_τ⟩ := hr₀_mem
    let b := ((assemble l R).contourHeights 0).getD r₀ 0
    have hmin : ∀ q, r₀ ≤ q → q ≤ (exploredLabels l 0).length →
        b ≤ ((assemble l R).contourHeights 0).getD q 0 := by
      intro q hq1 hq2
      exact hr₀_min q (by rw [Finset.mem_Icc]; exact ⟨le_trans hr₀_i hq1, hq2⟩)
    have hLr₀ := getD_contourLabels_assemble l R hr₀_τ rfl hmin
    have hb_le_Hi : b ≤ ((assemble l R).contourHeights 0).getD i 0 := by
      apply hr₀_min i
      rw [Finset.mem_Icc]
      exact ⟨le_rfl, le_trans hip (le_of_lt hp_lt)⟩
    have hSb_le : ((l.take b).map fun a => (a.incr : ℤ)).sum ≤ Y + c := by
      rw [← hLr₀]
      exact hc r₀ hr₀_i (le_trans hr₀_τ hτ_le) hb_le_Hi
    have hb_le_ℓ : b ≤ l.length := by omega
    let j := b / k + 1
    let jk := j * k
    have hjk_form : jk = k * (b / k) + k := by
      dsimp [jk, j]
      rw [Nat.add_mul, Nat.mul_comm (b / k) k, Nat.one_mul]
    have hb_lt_jk : b < jk := by
      have hmod : b % k < k := Nat.mod_lt b hk
      have hdiv : k * (b / k) + b % k = b := Nat.div_add_mod b k
      omega
    have hjk_le_bk : jk ≤ b + k := by
      have hmod : b % k < k := Nat.mod_lt b hk
      have hdiv : k * (b / k) + b % k = b := Nat.div_add_mod b k
      omega
    have hjk_sub_b_le_k : jk - b ≤ k := by omega
    have hjk_le_ℓ : jk ≤ l.length := by
      have hjk_le_Hi : jk ≤ ((assemble l R).contourHeights 0).getD i 0 + k := by omega
      omega
    have hjk_m_le : jk + m ≤ l.length := by omega
    have hno_seg : |(((l.drop b).take (jk - b)).map fun a => (a.incr : ℤ)).sum| < c := by
      have hnot := hosc
      unfold Oscillates at hnot
      exact not_le.mp (fun hle =>
        hnot ⟨b, jk - b, hjk_sub_b_le_k, hle⟩)
    have hseg_eq : (((l.drop b).take (jk - b)).map fun a => (a.incr : ℤ)).sum =
        ((l.take jk).map fun a => (a.incr : ℤ)).sum -
          ((l.take b).map fun a => (a.incr : ℤ)).sum :=
      prefixSum_sub l (by omega) hjk_le_ℓ
    have hSb_lt : ((l.take jk).map fun a => (a.incr : ℤ)).sum ≤ Y + 2 * (c : ℤ) - 1 := by
      have h1 : |((l.take jk).map fun a => (a.incr : ℤ)).sum -
          ((l.take b).map fun a => (a.incr : ℤ)).sum| < (c : ℤ) := by
        rw [← hseg_eq]
        exact hno_seg
      have h2 : ((l.take jk).map fun a => (a.incr : ℤ)).sum -
          ((l.take b).map fun a => (a.incr : ℤ)).sum < (c : ℤ) := (abs_lt.mp h1).2
      have hYc : Y + (c : ℤ) = Y + c := rfl
      omega
    have hr₀_lt_τjk : r₀ < (exploredLabels (l.take jk) 0).length := by
      by_contra hnot
      have hge : (exploredLabels (l.take jk) 0).length ≤ r₀ := Nat.le_of_not_lt hnot
      have hmin' := le_getD_contourHeights_assemble l R (j := jk) hge hr₀_τ
      have hmin_eq : min jk l.length = jk := min_eq_left hjk_le_ℓ
      rw [hmin_eq] at hmin'
      omega
    let τjk := (exploredLabels (l.take jk) 0).length
    let l₃ := (l.drop jk).take m
    let Sjk := ((l.take jk).map fun a => (a.incr : ℤ)).sum
    have hτjk_gt_i : i < τjk := by omega
    have hτjm_le : τjk + (exploredLabels l₃ 0).length ≤ (exploredLabels l 0).length := by
      have hlen_eq := exploredLabels_take_add_length l jk m 0
      have hle2 := length_exploredLabels_take_le l (jk + m) 0
      dsimp [τjk, l₃]
      omega
    let P : List ℤ := exploredLabels l₃ Sjk ++ [Sjk + (l₃.map fun a => (a.incr : ℤ)).sum]
    have hP_ge : ∀ t, t ≤ (exploredLabels l₃ 0).length → Y ≤ P.getD t 0 := by
      intro t ht
      have hblock := getD_contourLabels_assemble_block l R jk m ht
      have hYt := hY (τjk + t) (by omega) (by omega)
      -- hYt : Y ≤ L.getD (τjk + t) 0
      have hτjk_len : (exploredLabels (l.take jk) 0).length = τjk := rfl
      have hblock' : ((assemble l R).contourLabels 0).getD (τjk + t) 0 = P.getD t 0 := by
        dsimp [τjk, P, l₃, Sjk]
        exact hblock
      rw [← hblock']
      exact hYt
    let x : ℤ := ((2 * c + 1 : ℕ) : ℤ)
    have hSafe : SafeLine l₃ x := by
      apply safeLine_of_getD l₃ x .nil
      intro t ht
      have hP_len : t < P.length := by
        have hlen1 : (exploredLabels l₃ x).length = (exploredLabels l₃ Sjk).length :=
          length_exploredLabels_eq l₃ x Sjk
        dsimp [P]
        simp
        omega
      have hprefix := getD_contourLabels_assemble_prefix l₃ .nil x ht
      rw [hprefix]
      have hx_shift : exploredLabels l₃ x ++ [x + (l₃.map fun a => (a.incr : ℤ)).sum] =
          P.map (· + (x - Sjk)) := by
        have hadd := exploredLabels_add l₃ Sjk (x - Sjk)
        have hx_eq : Sjk + (x - Sjk) = x := by ring
        rw [hx_eq] at hadd
        dsimp [P]
        rw [hadd, List.map_append, List.map_singleton]
        congr 1
        ring_nf
      rw [hx_shift, getD_map_add_succ P (x - Sjk) hP_len]
      have ht0 : t ≤ (exploredLabels l₃ 0).length := by
        rw [← length_exploredLabels_eq l₃ x 0]
        exact ht
      have hYt := hP_ge t ht0
      have hx_val : x = 2 * (c : ℤ) + 1 := by dsimp [x]
      linarith
    refine ⟨j, ?_, ?_⟩
    · simpa [jk] using hjk_m_le
    · simpa [jk, l₃, x] using hSafe

open scoped Classical in
/-- **Witnesses of a common increase time.** Let the labels be at least `Y` in the window
`[i, i']` of the contour, and at most `Y + c` at the corners of the window that are not higher
than the corner `i`. If the heights are between `H i + k + m` and `h` on a part `[p, p']` of the
window, then at least `(p' - p - h) / 2` vertices are first visited at most at `i'` and have an
ancestral line either with a large oscillation, or with a safe segment of `m` steps: this segment
starts at a height multiple of `k`, and is safe from the relative label `2 * c + 1`. -/
theorem sub_le_tsum_safeLine_or_oscillates (T : IncrementTree) {i i' p p' h k m c : ℕ} {Y : ℤ}
    (hk : 1 ≤ k) (hip : i ≤ p) (hpp : p ≤ p') (hpi : p' ≤ i')
    (hi' : i' ≤ 2 * T.numNodes)
    (hY : ∀ r, i ≤ r → r ≤ i' → Y ≤ (T.contourLabels 0).getD r 0)
    (hc : ∀ r, i ≤ r → r ≤ i' → (T.contourHeights 0).getD r 0 ≤ (T.contourHeights 0).getD i 0 →
      (T.contourLabels 0).getD r 0 ≤ Y + c)
    (hlow : ∀ r, p ≤ r → r ≤ p' → (T.contourHeights 0).getD i 0 + k + m ≤
      (T.contourHeights 0).getD r 0)
    (hhigh : ∀ r, p ≤ r → r ≤ p' → (T.contourHeights 0).getD r 0 ≤ h) :
    ((p' - p - h : ℕ) : ℝ≥0∞) ≤ 2 * ∑' u : List SpineStep × IncrementTree,
      if assemble u.1 u.2 = T ∧ (exploredLabels u.1 0).length ≤ i' ∧ u.1.length ≤ h ∧
          ((∃ j, j * k + m ≤ u.1.length ∧
              SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
            Oscillates k c u.1) then 1 else 0 := by
  classical
  have hbase := sub_le_tsum_assemble_eq T hpp (le_trans hpi hi') (hhigh p le_rfl hpp)
  refine le_trans hbase ?_
  gcongr
  by_cases hA : assemble u.1 u.2 = T ∧ p < (exploredLabels u.1 0).length ∧
      (exploredLabels u.1 0).length ≤ p'
  · have hw := witness_condition (T := T) hk hip hpp hpi hY hc hlow hhigh
      hA.1 hA.2.1 hA.2.2
    have hC : assemble u.1 u.2 = T ∧ (exploredLabels u.1 0).length ≤ i' ∧ u.1.length ≤ h ∧
        ((∃ j, j * k + m ≤ u.1.length ∧
            SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
          Oscillates k c u.1) := ⟨hA.1, hw.1, hw.2.1, hw.2.2⟩
    rw [ite_eq_left hA, ite_eq_left hC]
  · rw [ite_eq_right hA]
    split_ifs <;> simp

end BrownianMap.IncrementTree

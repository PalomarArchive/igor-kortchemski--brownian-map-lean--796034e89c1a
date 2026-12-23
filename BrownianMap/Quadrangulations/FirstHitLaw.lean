/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.DecoratedChain
public import BrownianMap.Quadrangulations.FirstHit
public import BrownianMap.Quadrangulations.FreeTreeEstimates
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The law of the line of the first zero

The ancestral line of the first zero, read from the zero up to an upper level, has the law of the
spine chain.
-/

@[expose] public section

open scoped ENNReal Classical

namespace BrownianMap

namespace IncrementTree

open SpineChain

/-- The children after the line at its first vertex, or `R` if the line has no step. -/
def headAfter : List SpineStep → IncrementTree → IncrementTree
  | [], R => R
  | a :: _, _ => a.after

/-- The ancestral line read from its last vertex, which carries `R`, up to its first vertex, of
label `x`: the elements give the tree on the side after the line at the current vertex, and the
label of the next vertex. -/
def ascent : List SpineStep → ℤ → IncrementTree → List (IncrementTree × ℕ)
  | [], _, _ => []
  | a :: l, x, R => ascent l (x + a.incr) R ++ [(headAfter l R, x.toNat)]

/-- The elements of a decorated path up to the first one whose next state is `b`, or the whole path
if there is none. -/
def upTo (b : ℕ) : List (IncrementTree × ℕ) → List (IncrementTree × ℕ)
  | [] => []
  | (T, j) :: q => if j = b then [(T, j)] else (T, j) :: upTo b q

/-- The label at the vertex reached after `i` steps of a line starting at `x`. -/
private def labelAt (l : List SpineStep) (x : ℤ) (i : ℕ) : ℤ :=
  x + ((l.take i).map fun a => (a.incr : ℤ)).sum

private lemma labelAt_zero (l : List SpineStep) (x : ℤ) : labelAt l x 0 = x := by
  simp [labelAt]

private lemma labelAt_cons (a : SpineStep) (l : List SpineStep) (x : ℤ) (i : ℕ) :
    labelAt (a :: l) x (i + 1) = labelAt l (x + a.incr) i := by
  simp [labelAt, List.take_succ_cons, List.map_cons, List.sum_cons, add_assoc]

private lemma labelAt_length (l : List SpineStep) (x : ℤ) :
    labelAt l x l.length = x + (l.map fun a => (a.incr : ℤ)).sum := by
  simp [labelAt]

/-- Positivity of the labels before the end of a first-hit line. -/
private lemma IsFirstHit.labelAt_pos {l : List SpineStep} {x : ℤ} (h : IsFirstHit l x) :
    ∀ i < l.length, 0 < labelAt l x i := by
  induction l generalizing x with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    simp only [IsFirstHit] at h
    intro i hi
    cases i with
    | zero => simpa [labelAt] using h.1
    | succ i =>
      rw [labelAt_cons]
      exact ih h.2.2 i (by simpa using hi)

private lemma IsFirstHit.labelAt_length_zero {l : List SpineStep} {x : ℤ} (h : IsFirstHit l x) :
    labelAt l x l.length = 0 := by
  rw [labelAt_length]
  exact h.add_sum_eq_zero

/-- A first-hit line from a level at least `b` passes through `b`. -/
private lemma IsFirstHit.exists_labelAt_eq {l : List SpineStep} {x : ℤ} (h : IsFirstHit l x)
    {b : ℤ} (hb : 0 < b) (hbx : b ≤ x) : ∃ i, i < l.length ∧ labelAt l x i = b := by
  induction l generalizing x b with
  | nil =>
    simp only [IsFirstHit] at h
    omega
  | cons a l ih =>
    simp only [IsFirstHit] at h
    by_cases hxb : b = x
    · exact ⟨0, by simp, by simp [labelAt, hxb]⟩
    · have hlt : b < x := lt_of_le_of_ne hbx hxb
      have hsign : (-1 : ℤ) ≤ a.incr := by
        cases a.incr <;> simp
      have hle : b ≤ x + a.incr := by omega
      obtain ⟨i, hi, hlab⟩ := ih h.2.2 hb hle
      exact ⟨i + 1, by simp [hi], by rw [labelAt_cons]; exact hlab⟩

private lemma ascent_length (l : List SpineStep) (x : ℤ) (R : IncrementTree) :
    (ascent l x R).length = l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [ascent, ih]

private lemma headAfter_append (l₁ l₂ : List SpineStep) (R : IncrementTree) :
    headAfter (l₁ ++ l₂) R = headAfter l₁ (headAfter l₂ R) := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih => rfl

private lemma ascent_append (l₁ l₂ : List SpineStep) (x : ℤ) (R : IncrementTree) :
    ascent (l₁ ++ l₂) x R =
      ascent l₂ (x + (l₁.map fun a => (a.incr : ℤ)).sum) R ++ ascent l₁ x (headAfter l₂ R) := by
  induction l₁ generalizing x with
  | nil => simp [ascent]
  | cons a l₁ ih =>
    simp only [ascent, List.cons_append, List.map_cons, List.sum_cons]
    rw [ih (x + a.incr), List.append_assoc]
    rw [headAfter_append, add_assoc]

private lemma ascent_ofFn (m : ℕ) (step : Fin m → SpineStep) (x : ℤ) (R : IncrementTree) :
    ascent (List.ofFn step) x R =
      List.ofFn fun j : Fin m =>
        (if h : j.1 = 0 then R else (step ⟨m - j.1, by omega⟩).after,
          (labelAt (List.ofFn step) x (m - 1 - j.1)).toNat) := by
  induction m generalizing x R with
  | zero => simp [ascent]
  | succ m ih =>
    let a : SpineStep := step 0
    let step' : Fin m → SpineStep := fun i => step i.succ
    have hstep : step = Fin.cons a step' := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro k; rfl
    have hcons : List.ofFn step = a :: List.ofFn step' := by
      rw [hstep, List.ofFn_cons]
    rw [hcons, ascent, ih step' (x + (a.incr : ℤ)) R]
    rw [List.ofFn_succ']
    rw [List.concat_eq_append]
    have hfirst :
        (List.ofFn fun j : Fin m =>
          (if h : j.1 = 0 then R else (step' ⟨m - j.1, by omega⟩).after,
            (labelAt (List.ofFn step') (x + (a.incr : ℤ)) (m - 1 - j.1)).toNat)) =
        (List.ofFn fun j : Fin m =>
          (if h : (Fin.castSucc j).1 = 0 then R
            else (step ⟨m + 1 - (Fin.castSucc j).1, by omega⟩).after,
            (labelAt (a :: List.ofFn step') x (m + 1 - 1 - (Fin.castSucc j).1)).toNat)) := by
      apply List.ofFn_inj.mpr
      funext j
      simp only [Fin.val_castSucc]
      apply Prod.ext
      · dsimp only
        by_cases hj : j.1 = 0
        · simp [hj]
        · simp only [hj, dite_eq_right, not_false_eq_true]
          simp only [step']
          congr 1
          congr 1
          apply Fin.ext
          simp
          omega
      · dsimp only
        have h1 : m + 1 - 1 - j.1 = (m - 1 - j.1) + 1 := by omega
        rw [h1, labelAt_cons]
    rw [hfirst]
    have hlast :
        (headAfter (List.ofFn step') R, x.toNat) =
        (if h : (Fin.last m).1 = 0 then R
          else (step ⟨m + 1 - (Fin.last m).1, by omega⟩).after,
          (labelAt (a :: List.ofFn step') x (m + 1 - 1 - (Fin.last m).1)).toNat) := by
      apply Prod.ext
      · dsimp only
        simp only [Fin.val_last]
        cases m with
        | zero => simp [headAfter]
        | succ m' =>
          have hcons' : List.ofFn step' = step' 0 :: List.ofFn (fun i : Fin m' => step' i.succ) :=
            List.ofFn_succ
          rw [hcons']
          simp only [headAfter]
          have hne : m' + 1 ≠ 0 := by omega
          simp only [hne, dite_false]
          have h0 : (0 : Fin (m' + 1)).succ = (1 : Fin (m' + 1 + 1)) := by
            apply Fin.ext
            simp
          have h1 : (⟨m' + 1 + 1 - (m' + 1), by omega⟩ : Fin (m' + 1 + 1)) = 1 := by
            apply Fin.ext
            simp
          simp only [step', h0, h1]
      · dsimp only
        have h0 : m + 1 - 1 - m = 0 := by omega
        simp only [Fin.val_last, h0, labelAt_zero]
    rw [hlast]

/-- The weight of one step of an ancestral line. -/
private noncomputable def stepW (a : SpineStep) : ℝ≥0∞ :=
  3⁻¹ * (a.before.weight * a.after.weight)

/-- The weight of an ancestral line. -/
private noncomputable def lineW (l : List SpineStep) : ℝ≥0∞ :=
  (l.map stepW).prod

private lemma lineW_eq_map (l : List SpineStep) :
    lineW l = (l.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod := rfl

private lemma lineW_append (l₁ l₂ : List SpineStep) :
    lineW (l₁ ++ l₂) = lineW l₁ * lineW l₂ := by
  simp [lineW, List.map_append, List.prod_append]

/-- A line avoids a level from a given starting label. -/
private def AvoidsLabel (b : ℤ) : List SpineStep → ℤ → Prop
  | [], _ => True
  | a :: l, x => x ≠ b ∧ AvoidsLabel b l (x + a.incr)

/-- A first-hit line from `b` that does not visit `b` again after its start. -/
private def IsAvoidingFirstHit (b : ℤ) (l : List SpineStep) : Prop :=
  IsFirstHit l b ∧
    match l with
    | [] => True
    | a :: l' => AvoidsLabel b l' (b + a.incr)

private lemma AvoidsLabel.labelAt_ne {b : ℤ} {l : List SpineStep} {x : ℤ}
    (h : AvoidsLabel b l x) : ∀ i < l.length, labelAt l x i ≠ b := by
  induction l generalizing x with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => simpa [labelAt] using h.1
    | succ i =>
      rw [labelAt_cons]
      exact ih h.2 i (by simpa using hi)

private lemma AvoidsLabel.of_labelAt_ne {b : ℤ} {l : List SpineStep} {x : ℤ}
    (h : ∀ i < l.length, labelAt l x i ≠ b) : AvoidsLabel b l x := by
  induction l generalizing x with
  | nil => trivial
  | cons a l ih =>
    refine ⟨?_, ?_⟩
    · simpa [labelAt] using h 0 (by simp)
    · apply ih
      intro i hi
      rw [← labelAt_cons]
      exact h (i + 1) (by simp [hi])

/-- A line with a given endpoint whose partial trees are all positive. -/
private def IsPosPrefix : List SpineStep → ℤ → Prop
  | [], x => 0 < x
  | a :: l, x => 0 < x ∧ a.before.AllPos x ∧ IsPosPrefix l (x + a.incr)

/-- A positive prefix from `x` to `b`. -/
private def PosPath (b : ℕ) (x : ℕ) (l : List SpineStep) : Prop :=
  IsPosPrefix l (x : ℤ) ∧ (x : ℤ) + (l.map fun a => (a.incr : ℤ)).sum = (b : ℤ)

private lemma IsPosPrefix.labelAt_pos {l : List SpineStep} {x : ℤ} (h : IsPosPrefix l x) :
    ∀ i ≤ l.length, 0 < labelAt l x i := by
  induction l generalizing x with
  | nil =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa [labelAt, IsPosPrefix] using h
  | cons a l ih =>
    simp only [IsPosPrefix] at h
    intro i hi
    cases i with
    | zero => simpa [labelAt] using h.1
    | succ i =>
      rw [labelAt_cons]
      exact ih h.2.2 i (by simpa using hi)

private lemma take_append_add_length {α : Type*} (l₁ l₂ : List α) (i : ℕ) :
    (l₁ ++ l₂).take (i + l₁.length) = l₁ ++ l₂.take i := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    have h : i + (l₁.length + 1) = (i + l₁.length) + 1 := by omega
    rw [List.cons_append, List.length_cons, h, List.take_succ_cons]
    congr 1

private lemma labelAt_append (l₁ l₂ : List SpineStep) (x : ℤ) (i : ℕ) :
    labelAt (l₁ ++ l₂) x (i + l₁.length) = labelAt l₂ (labelAt l₁ x l₁.length) i := by
  simp [labelAt, take_append_add_length, add_assoc]

private lemma int_toNat_ne_of_pos_ne {z : ℤ} {b : ℕ} (hz : 0 < z) (hne : z ≠ b) : z.toNat ≠ b := by
  intro h
  apply hne
  have hnn : 0 ≤ z := le_of_lt hz
  have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hnn
  rw [← hz_eq, h]

private lemma ascent_eq_ofFn_list (l : List SpineStep) (x : ℤ) (R : IncrementTree) :
    ascent l x R =
      List.ofFn fun j : Fin l.length =>
        (if h : j.1 = 0 then R else (l.get ⟨l.length - j.1, by omega⟩).after,
          (labelAt l x (l.length - 1 - j.1)).toNat) := by
  have h := ascent_ofFn l.length l.get x R
  simpa [List.ofFn_get] using h

private lemma map_snd_ascent (l : List SpineStep) (x : ℤ) (R : IncrementTree) :
    (ascent l x R).map Prod.snd =
      List.ofFn fun j : Fin l.length => (labelAt l x (l.length - 1 - j.1)).toNat := by
  rw [ascent_eq_ofFn_list, List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext j
  simp

private lemma getLast?_append_singleton {α : Type*} (q : List α) (x : α) :
    (q ++ [x]).getLast? = some x := by
  induction q with
  | nil => simp
  | cons a q ih =>
    cases q with
    | nil => simp
    | cons b q =>
      change (a :: b :: (q ++ [x])).getLast? = some x
      rw [List.getLast?_cons_cons]
      exact ih

private lemma dropLast_append_singleton {α : Type*} (q : List α) (x : α) :
    (q ++ [x]).dropLast = q := by
  induction q with
  | nil => simp
  | cons a q ih =>
    rw [List.cons_append, List.dropLast_cons_of_ne_nil (by simp)]
    simp [ih]

private lemma map_snd_ascent_avoiding (b : ℕ) (l : List SpineStep) (R : IncrementTree)
    (hb : 1 ≤ b) (h : IsAvoidingFirstHit (b : ℤ) l) :
    ((ascent l (b : ℤ) R).map Prod.snd).getLast? = some b ∧
      ∀ j ∈ ((ascent l (b : ℤ) R).map Prod.snd).dropLast, j ≠ b := by
  cases l with
  | nil =>
    simp only [IsAvoidingFirstHit, IsFirstHit] at h
    omega
  | cons a l' =>
    rw [map_snd_ascent]
    have hm : (a :: l').length = l'.length + 1 := rfl
    rw [hm, List.ofFn_succ', List.concat_eq_append]
    constructor
    · rw [getLast?_append_singleton]
      congr 1
      simp only [Fin.val_last]
      have hzero : (l'.length + 1) - 1 - l'.length = 0 := by omega
      simp only [hzero, labelAt_zero, Int.toNat_natCast]
    · rw [dropLast_append_singleton]
      intro j hj
      simp only [List.mem_ofFn] at hj
      rcases hj with ⟨i, rfl⟩
      simp only [Fin.val_castSucc]
      have hpos : 0 < labelAt (a :: l') (b : ℤ) ((l'.length + 1) - 1 - i.1) := by
        apply h.1.labelAt_pos
        omega
      have hne : labelAt (a :: l') (b : ℤ) ((l'.length + 1) - 1 - i.1) ≠ (b : ℤ) := by
        have heq : (l'.length + 1) - 1 - i.1 = (l'.length - i.1 - 1) + 1 := by omega
        rw [heq, labelAt_cons]
        exact h.2.labelAt_ne (l'.length - i.1 - 1) (by omega)
      exact int_toNat_ne_of_pos_ne hpos hne

private lemma upTo_append_of_ends_b (b : ℕ) (q q' : List (IncrementTree × ℕ))
    (hlast : (q.map Prod.snd).getLast? = some b)
    (hprev : ∀ j ∈ (q.map Prod.snd).dropLast, j ≠ b) :
    upTo b (q ++ q') = q := by
  induction q with
  | nil => simp at hlast
  | cons u q ih =>
    rcases u with ⟨T, j⟩
    cases q with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [upTo]
    | cons v q =>
      have hj : j ≠ b := by
        intro hjb
        have hmem : j ∈ (List.map Prod.snd ((T, j) :: v :: q)).dropLast := by
          simp only [List.map_cons]
          rw [List.dropLast_cons_of_ne_nil (by simp)]
          exact List.mem_cons_self
        exact hprev j hmem hjb
      simp only [List.cons_append, upTo, hj, ↓reduceIte]
      congr 1
      apply ih
      · simpa [List.map_cons, List.getLast?_cons_cons] using hlast
      · intro k hk
        apply hprev k
        simp only [List.map_cons]
        rw [List.dropLast_cons_of_ne_nil (by simp)]
        exact List.mem_cons_of_mem j hk

private lemma isFirstHit_iff_labelAt (l : List SpineStep) (x : ℤ) :
    IsFirstHit l x ↔
      (∀ i : Fin l.length,
        0 < labelAt l x i.1 ∧ (l.get i).before.AllPos (labelAt l x i.1)) ∧
      labelAt l x l.length = 0 := by
  induction l generalizing x with
  | nil =>
    simp [IsFirstHit, labelAt]
  | cons a l ih =>
    constructor
    · rintro ⟨hx, hb, hrest⟩
      constructor
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [labelAt, hx, hb]
        · intro j
          have hj := (ih (x + a.incr)).1 hrest |>.1 j
          simpa [labelAt_cons] using hj
      · simpa [labelAt_cons] using (ih (x + a.incr)).1 hrest |>.2
    · rintro ⟨hforall, hlast⟩
      have h0 := hforall 0
      have hrest : IsFirstHit l (x + a.incr) := by
        apply (ih (x + a.incr)).2
        constructor
        · intro j
          have hj := hforall j.succ
          simpa [labelAt_cons] using hj
        · simpa [labelAt_cons] using hlast
      exact ⟨by simpa [labelAt] using h0.1, by simpa [labelAt] using h0.2, hrest⟩

private lemma IsAvoidingFirstHit.labelAt_ne_of_pos {b : ℤ} {l : List SpineStep}
    (h : IsAvoidingFirstHit b l) : ∀ i, 0 < i → i < l.length → labelAt l b i ≠ b := by
  cases l with
  | nil => intro i hi hlt; simp at hlt
  | cons a l' =>
    intro i hi hlt
    cases i with
    | zero => omega
    | succ j =>
      rw [labelAt_cons]
      exact h.2.labelAt_ne j (by simpa using hlt)

private lemma IsPosPrefix.isFirstHit_append {l₁ l₂ : List SpineStep} {x b : ℤ}
    (h₁ : IsPosPrefix l₁ x) (hsum : x + (l₁.map fun a => (a.incr : ℤ)).sum = b)
    (h₂ : IsFirstHit l₂ b) : IsFirstHit (l₁ ++ l₂) x := by
  induction l₁ generalizing x with
  | nil =>
    simp only [List.map_nil, List.sum_nil, add_zero] at hsum
    subst hsum
    simpa using h₂
  | cons a l₁ ih =>
    rcases h₁ with ⟨hx, hb, hrest⟩
    have hsum' : (x + a.incr) + (l₁.map fun a => (a.incr : ℤ)).sum = b := by
      simpa [List.map_cons, List.sum_cons, add_assoc] using hsum
    exact ⟨hx, hb, ih (x := x + (a.incr : ℤ)) hrest hsum'⟩

private lemma IsPosPrefix.isFirstHit_append_avoiding {b : ℤ} {l₁ l₂ : List SpineStep} {x : ℤ}
    (h₁ : IsPosPrefix l₁ x) (hsum : x + (l₁.map fun a => (a.incr : ℤ)).sum = b)
    (h₂ : IsAvoidingFirstHit b l₂) : IsFirstHit (l₁ ++ l₂) x :=
  h₁.isFirstHit_append hsum h₂.1

private lemma exists_split_of_visits {b : ℤ} (_hb : 0 < b) :
    ∀ (l : List SpineStep) (x : ℤ), IsFirstHit l x →
      (∃ i < l.length, labelAt l x i = b) →
      ∃ l₁ l₂, l = l₁ ++ l₂ ∧ IsPosPrefix l₁ x ∧
        x + (l₁.map fun a => (a.incr : ℤ)).sum = b ∧ IsAvoidingFirstHit b l₂ := by
  intro l
  induction l with
  | nil => intro x h hvis; rcases hvis with ⟨i, hi, _⟩; simp at hi
  | cons a l ih =>
    intro x h hvis
    rcases h with ⟨hx, hbpos, hrest⟩
    by_cases hxb : x = b
    · subst x
      by_cases hvis' : ∃ i < l.length, labelAt l (b + a.incr) i = b
      · obtain ⟨l₁, l₂, rfl, hp, hs, ha⟩ := ih (b + a.incr) hrest hvis'
        refine ⟨a :: l₁, l₂, rfl, ⟨hx, hbpos, hp⟩, ?_, ha⟩
        simp only [List.map_cons, List.sum_cons]
        rw [← add_assoc]
        exact hs
      · refine ⟨[], a :: l, rfl, ?_, ?_, ?_⟩
        · simpa [IsPosPrefix] using hx
        · simp
        · refine ⟨⟨hx, hbpos, hrest⟩, ?_⟩
          apply AvoidsLabel.of_labelAt_ne
          intro i hi
          exact fun heq => hvis' ⟨i, hi, heq⟩
    · have hvis' : ∃ i < l.length, labelAt l (x + a.incr) i = b := by
        rcases hvis with ⟨i, hi, hlab⟩
        cases i with
        | zero => exact absurd (by simpa [labelAt] using hlab) hxb
        | succ j =>
          refine ⟨j, by simpa using hi, ?_⟩
          rw [labelAt_cons] at hlab
          exact hlab
      obtain ⟨l₁, l₂, rfl, hp, hs, ha⟩ := ih (x + a.incr) hrest hvis'
      refine ⟨a :: l₁, l₂, rfl, ⟨hx, hbpos, hp⟩, ?_, ha⟩
      simp only [List.map_cons, List.sum_cons]
      rw [← add_assoc]
      exact hs

private lemma take_length_append {α : Type*} (l₁ l₂ : List α) :
    (l₁ ++ l₂).take l₁.length = l₁ := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih => simp [List.cons_append, ih]

private lemma split_unique {b x : ℤ} {l l₁ l₂ l₁' l₂' : List SpineStep}
    (hb : 0 < b) (heq : l = l₁ ++ l₂)
    (hs₁ : x + (l₁.map fun a => (a.incr : ℤ)).sum = b) (ha₁ : IsAvoidingFirstHit b l₂)
    (heq' : l = l₁' ++ l₂')
    (hs₁' : x + (l₁'.map fun a => (a.incr : ℤ)).sum = b) (ha₁' : IsAvoidingFirstHit b l₂') :
    l₁ = l₁' ∧ l₂ = l₂' := by
  have hlab_k (l₁ l₂ : List SpineStep) (heq : l = l₁ ++ l₂)
      (hs : x + (l₁.map fun a => (a.incr : ℤ)).sum = b) :
      labelAt l x l₁.length = b := by
    rw [heq]
    have h := labelAt_append l₁ l₂ x 0
    simp only [Nat.zero_add] at h
    rw [h, labelAt_zero, labelAt_length]
    exact hs
  have hl₂_ne : l₂ ≠ [] := by
    intro hnil
    have := ha₁.1
    rw [hnil] at this
    simp only [IsFirstHit] at this
    omega
  have hl₂'_ne : l₂' ≠ [] := by
    intro hnil
    have := ha₁'.1
    rw [hnil] at this
    simp only [IsFirstHit] at this
    omega
  have hl₂_pos : 0 < l₂.length := List.length_pos_of_ne_nil hl₂_ne
  have hl₂'_pos : 0 < l₂'.length := List.length_pos_of_ne_nil hl₂'_ne
  have hlen_l : l.length = l₁.length + l₂.length := by rw [heq, List.length_append]
  have hlen_l' : l.length = l₁'.length + l₂'.length := by rw [heq', List.length_append]
  have hlen_ne : l₁.length = l₁'.length := by
    have hk := hlab_k l₁ l₂ heq hs₁
    have hk' := hlab_k l₁' l₂' heq' hs₁'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let j := l₁'.length - l₁.length
      have hjpos : 0 < j := by omega
      have hjlt : j < l₂.length := by omega
      have hb_l₁ : labelAt l₁ x l₁.length = b := by rw [labelAt_length]; exact hs₁
      have heq_lab : labelAt l x l₁'.length = labelAt l₂ b j := by
        rw [heq, show l₁'.length = j + l₁.length by omega, labelAt_append, hb_l₁]
      have hne_b : labelAt l₂ b j ≠ b := ha₁.labelAt_ne_of_pos j hjpos hjlt
      exact hne_b (heq_lab.symm.trans hk')
    · let j := l₁.length - l₁'.length
      have hjpos : 0 < j := by omega
      have hjlt : j < l₂'.length := by omega
      have hb_l₁' : labelAt l₁' x l₁'.length = b := by rw [labelAt_length]; exact hs₁'
      have heq_lab : labelAt l x l₁.length = labelAt l₂' b j := by
        rw [heq', show l₁.length = j + l₁'.length by omega, labelAt_append, hb_l₁']
      have hne_b : labelAt l₂' b j ≠ b := ha₁'.labelAt_ne_of_pos j hjpos hjlt
      exact hne_b (heq_lab.symm.trans hk)
  have hl₁ : l₁ = l₁' := by
    have htake1 : l₁ = l.take l₁.length := by rw [heq, take_length_append]
    have htake2 : l₁' = l.take l₁'.length := by rw [heq', take_length_append]
    rw [htake1, htake2, hlen_ne]
  have hl₂ : l₂ = l₂' := by
    have : l₁ ++ l₂ = l₁ ++ l₂' := by rw [← heq, heq', hl₁]
    exact List.append_cancel_left this
  exact ⟨hl₁, hl₂⟩

/-- The sign corresponding to a difference of at most `1` in absolute value. -/
private noncomputable def signOfDiff (d : ℤ) : SignType :=
  if d = -1 then .neg else if d = 1 then .pos else .zero

private lemma signOfDiff_coe {d : ℤ} (h : d = -1 ∨ d = 0 ∨ d = 1) :
    (signOfDiff d : ℤ) = d := by
  rcases h with rfl | rfl | rfl <;> simp [signOfDiff]

/-- The label sequence decoded from a state list, read from the starting level `p.getLast` down to
`0`. -/
private def decodeZ (p : List ℕ) (i : Fin (p.length + 1)) : ℤ :=
  if h : i.1 < p.length then (p.get ⟨p.length - 1 - i.1, by omega⟩ : ℤ) else 0

private lemma decodeZ_last (p : List ℕ) (hp : p.length < p.length + 1) :
    decodeZ p ⟨p.length, hp⟩ = 0 := by
  simp [decodeZ]

private lemma IsFirstVisit.getLast?_eq {b i : ℕ} {p : List ℕ} (h : IsFirstVisit b i p) :
    p = [] ∧ i = b ∨ p.getLast? = some b := by
  induction p generalizing i with
  | nil =>
    left
    simp [IsFirstVisit] at h
    exact ⟨rfl, h⟩
  | cons j l ih =>
    simp only [IsFirstVisit] at h
    cases l with
    | nil =>
      right
      simp only [IsFirstVisit] at h
      simp [h.2]
    | cons k l =>
      right
      rcases ih h.2 with ⟨hnil, _⟩ | hlast
      · exact absurd hnil (by simp)
      · simpa using hlast

private lemma decodeZ_zero {b : ℕ} {p : List ℕ} (hp : IsFirstVisit b 0 p) (hb : 0 < b) :
    decodeZ p 0 = b := by
  have hne : p ≠ [] := by
    intro hnil
    simp [IsFirstVisit, hnil] at hp
    omega
  have hlast : p.getLast? = some b := by
    rcases IsFirstVisit.getLast?_eq hp with ⟨_, h0⟩ | h
    · omega
    · exact h
  have hlen : 0 < p.length := List.length_pos_of_ne_nil hne
  have hgetlast : p.getLast hne = b := by
    have h := hlast
    rw [List.getLast?_eq_some_getLast hne] at h
    exact Option.some.inj h
  have hlast_eq : p.get ⟨p.length - 1, by omega⟩ = p.getLast hne := by
    simp [List.getLast_eq_getElem]
  have hcond : (0 : Fin (p.length + 1)).1 < p.length := by simpa using hlen
  simp only [decodeZ]
  rw [dite_eq_left hcond]
  change (↑(p.get ⟨p.length - 1 - (0 : Fin (p.length + 1)).1, by omega⟩) : ℤ) = (b : ℤ)
  have hgeteq : p.get ⟨p.length - 1 - (0 : Fin (p.length + 1)).1, by omega⟩ =
      p.get ⟨p.length - 1, by omega⟩ := by
    congr 1
  rw [hgeteq, hlast_eq, hgetlast]

/-- A state list of the spine chain whose decoded labels have valid increments and stay positive. -/
private def ValidStatePath (b : ℕ) (p : List ℕ) : Prop :=
  0 < b ∧ IsFirstVisit b 0 p ∧ (∀ s ∈ p, 0 < s) ∧
    (∀ i : Fin p.length,
      decodeZ p i.succ - decodeZ p (Fin.castSucc i) = -1 ∨
        decodeZ p i.succ - decodeZ p (Fin.castSucc i) = 0 ∨
        decodeZ p i.succ - decodeZ p (Fin.castSucc i) = 1)

private noncomputable def decodeIncs (p : List ℕ) : Fin p.length → SignType :=
  fun i => signOfDiff (decodeZ p i.succ - decodeZ p (Fin.castSucc i))

private noncomputable def decodeAfter (p : List ℕ) (T : Fin p.length → IncrementTree)
    (A0 : IncrementTree) (i : Fin p.length) : IncrementTree :=
  if h : i.1 = 0 then A0 else T ⟨p.length - i.1, by have := i.2; omega⟩

private def decList (p : List ℕ) (T : Fin p.length → IncrementTree) : List (IncrementTree × ℕ) :=
  List.ofFn fun i => (T i, p.get i)

private lemma decList_get (p : List ℕ) (T : Fin p.length → IncrementTree)
    (i : Fin p.length) :
    (decList p T).get ⟨i.1, by simp [decList]⟩ = (T i, p.get i) := by
  unfold decList
  rw [List.get_ofFn]
  congr 1

private lemma decList_get_eq {p : List ℕ} {T T' : Fin p.length → IncrementTree}
    (h : decList p T = decList p T') (i : Fin p.length) : T i = T' i := by
  have hget := congrArg (fun l : List (IncrementTree × ℕ) => l[i.1]?) h
  have hlen1 : i.1 < (decList p T).length := by simp [decList]
  have hlen2 : i.1 < (decList p T').length := by simp [decList]
  rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2] at hget
  have h1 : (decList p T)[i.1]'hlen1 = (T i, p.get i) := by
    simpa using decList_get p T i
  have h2 : (decList p T')[i.1]'hlen2 = (T' i, p.get i) := by
    simpa using decList_get p T' i
  have hpair : (T i, p.get i) = (T' i, p.get i) := by
    rw [← h1, ← h2]
    exact Option.some.inj hget
  exact congrArg Prod.fst hpair

private noncomputable def decodeLine (p : List ℕ) (T : Fin p.length → IncrementTree)
    (B : Fin p.length → IncrementTree) (A0 : IncrementTree) : List SpineStep :=
  List.ofFn fun i => { before := B i, incr := decodeIncs p i, after := decodeAfter p T A0 i }

private lemma decodeLine_get (p : List ℕ) (T B : Fin p.length → IncrementTree) (A0 : IncrementTree)
    (i : Fin p.length) (hi : i.1 < (decodeLine p T B A0).length) :
    (decodeLine p T B A0).get ⟨i.1, hi⟩ =
      { before := B i, incr := decodeIncs p i, after := decodeAfter p T A0 i } := by
  have hlen : (decodeLine p T B A0).length = p.length := by simp [decodeLine]
  have hi' : i.1 < p.length := hi.trans_eq hlen
  change (decodeLine p T B A0)[i.1]'(by simp [decodeLine]) = _
  unfold decodeLine
  rw [List.getElem_ofFn]

private lemma decodeLine_fields_eq {p : List ℕ} {T : Fin p.length → IncrementTree}
    {B B' : Fin p.length → IncrementTree} {A0 A0' : IncrementTree}
    (h : decodeLine p T B A0 = decodeLine p T B' A0') (i : Fin p.length) :
    B i = B' i ∧ decodeAfter p T A0 i = decodeAfter p T A0' i := by
  have hlen : i.1 < (decodeLine p T B A0).length := by simp [decodeLine, i.2]
  have hlen' : i.1 < (decodeLine p T B' A0').length := by simp [decodeLine, i.2]
  have hget := congrArg (fun l : List SpineStep => l[i.1]?) h
  rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hlen'] at hget
  have hpair := Option.some.inj hget
  have h1 : (decodeLine p T B A0)[i.1]'hlen =
      ({ before := B i, incr := decodeIncs p i, after := decodeAfter p T A0 i } : SpineStep) := by
    simpa using decodeLine_get p T B A0 i (by simp [decodeLine])
  have h2 : (decodeLine p T B' A0')[i.1]'hlen' =
      ({ before := B' i, incr := decodeIncs p i, after := decodeAfter p T A0' i } : SpineStep) := by
    simpa using decodeLine_get p T B' A0' i (by simp [decodeLine])
  have hstruct :
      ({ before := B i, incr := decodeIncs p i, after := decodeAfter p T A0 i } : SpineStep) =
      { before := B' i, incr := decodeIncs p i, after := decodeAfter p T A0' i } := by
    rw [← h1, ← h2]
    exact hpair
  exact ⟨congrArg SpineStep.before hstruct, congrArg SpineStep.after hstruct⟩

private lemma labelAt_succ (l : List SpineStep) (x : ℤ) {i : ℕ} (hi : i < l.length) :
    labelAt l x (i + 1) = labelAt l x i + (l.get ⟨i, hi⟩).incr := by
  induction l generalizing x i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp [labelAt]
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have hget : (a :: l).get ⟨i + 1, hi⟩ = l.get ⟨i, hi'⟩ := by simp
      rw [hget]
      have hL : labelAt (a :: l) x (i + 1 + 1) = labelAt l (x + (a.incr : ℤ)) (i + 1) := by
        rw [show i + 1 + 1 = (i + 1) + 1 by omega, labelAt_cons]
      have hR : labelAt (a :: l) x (i + 1) = labelAt l (x + (a.incr : ℤ)) i := by
        rw [labelAt_cons]
      rw [hL, hR]
      exact ih (x + (a.incr : ℤ)) hi'

private lemma labelAt_decodeLine (b : ℕ) {p : List ℕ} (hp : ValidStatePath b p)
    (T B : Fin p.length → IncrementTree) (A0 : IncrementTree) :
    ∀ (i : ℕ) (hi : i ≤ p.length),
      labelAt (decodeLine p T B A0) (b : ℤ) i = decodeZ p ⟨i, by omega⟩ := by
  intro i
  induction i with
  | zero =>
    intro hi
    simp only [labelAt_zero]
    exact (decodeZ_zero hp.2.1 hp.1).symm
  | succ i ih =>
    intro hi
    have hilt : i < p.length := by omega
    have hlt : i < (decodeLine p T B A0).length := by simpa [decodeLine] using hilt
    rw [labelAt_succ _ _ hlt]
    have hget : (decodeLine p T B A0).get ⟨i, hlt⟩ =
        { before := B ⟨i, hilt⟩, incr := decodeIncs p ⟨i, hilt⟩,
          after := decodeAfter p T A0 ⟨i, hilt⟩ } := by
      have hlt' : i < (List.ofFn (fun k : Fin p.length =>
          ({ before := B k, incr := decodeIncs p k,
             after := decodeAfter p T A0 k } : SpineStep))).length := by
        simpa [decodeLine] using hlt
      change (List.ofFn (fun k : Fin p.length =>
          ({ before := B k, incr := decodeIncs p k,
             after := decodeAfter p T A0 k } : SpineStep))).get ⟨i, hlt'⟩ = _
      rw [List.get_ofFn]
      have hidx : (Fin.cast (by simp) ⟨i, hlt'⟩ : Fin p.length) = ⟨i, hilt⟩ := by
        apply Fin.ext
        simp
      rw [hidx]
    rw [hget, ih (by omega)]
    simp only [decodeIncs]
    have hdiff := hp.2.2.2 ⟨i, hilt⟩
    rw [signOfDiff_coe hdiff]
    have hcast : (Fin.castSucc ⟨i, hilt⟩ : Fin (p.length + 1)) = ⟨i, by omega⟩ := by
      apply Fin.ext
      simp
    have hsucc : (⟨i, hilt⟩ : Fin p.length).succ = ⟨i + 1, by omega⟩ := by
      apply Fin.ext
      simp
    have hfin : (⟨i + 1, by omega⟩ : Fin (p.length + 1)) = ⟨i + 1, by omega⟩ := by
      apply Fin.ext
      simp
    rw [hcast, hsucc, hfin]
    ring

private lemma ValidStatePath.length_pos {b : ℕ} {p : List ℕ} (hp : ValidStatePath b p) :
    0 < p.length := by
  have hne : p ≠ [] := by
    intro hnil
    have h0 : (0 : ℕ) = b := by simpa [IsFirstVisit, hnil] using hp.2.1
    exact (Nat.ne_of_lt hp.1) h0
  exact List.length_pos_of_ne_nil hne

private lemma ValidStatePath.decodeZ_pos {b : ℕ} {p : List ℕ} (hp : ValidStatePath b p)
    (i : Fin p.length) : 0 < decodeZ p (Fin.castSucc i) := by
  have hi : i.1 < p.length := i.2
  simp only [decodeZ, Fin.val_castSucc]
  rw [dite_eq_left hi]
  have hmem : p.get ⟨p.length - 1 - i.1, by omega⟩ ∈ p := List.get_mem _ _
  exact Nat.cast_pos.mpr (hp.2.2.1 _ hmem)

private lemma IsFirstVisit.get_ne_of_lt_pred {b i : ℕ} {p : List ℕ} (h : IsFirstVisit b i p) :
    ∀ j (hj : j < p.length), j + 1 < p.length → p.get ⟨j, hj⟩ ≠ b := by
  induction p generalizing i with
  | nil => intro j hj; simp at hj
  | cons a l ih =>
    simp only [IsFirstVisit] at h
    intro j hj hlt
    cases j with
    | zero =>
      have hlpos : 0 < l.length := by simpa using hlt
      have hne : l ≠ [] := List.length_pos_iff.mp hlpos
      rcases l with _ | ⟨c, l'⟩
      · contradiction
      · have h2 := h.2
        simp only [IsFirstVisit] at h2
        intro hEq
        exact h2.1 hEq
    | succ j =>
      have hlt' : j + 1 < l.length := by simpa using hlt
      have hj' : j < l.length := by omega
      exact ih h.2 j hj' hlt'

private lemma ascent_decodeLine (b : ℕ) {p : List ℕ} (hp : ValidStatePath b p)
    (T B : Fin p.length → IncrementTree) (A0 : IncrementTree) :
    ascent (decodeLine p T B A0) (b : ℤ) (T ⟨0, hp.length_pos⟩) = decList p T := by
  have hpos := hp.length_pos
  let step : Fin p.length → SpineStep :=
    fun i => { before := B i, incr := decodeIncs p i, after := decodeAfter p T A0 i }
  have hlin : decodeLine p T B A0 = List.ofFn step := rfl
  change ascent (List.ofFn step) (b : ℤ) (T ⟨0, hpos⟩) = decList p T
  rw [ascent_ofFn]
  apply List.ofFn_inj.mpr
  funext j
  apply Prod.ext
  · dsimp only [step]
    by_cases hj : j.1 = 0
    · have hj' : j = ⟨0, hpos⟩ := by apply Fin.ext; exact hj
      rw [hj']
      simp
    · simp only [hj, dite_eq_right, not_false_eq_true]
      unfold decodeAfter
      have hne0 : ¬ (⟨p.length - j.1, by omega⟩ : Fin p.length).1 = 0 := by
        have hpos : 0 < p.length - j.1 := Nat.sub_pos_of_lt j.2
        simpa using (Nat.ne_of_gt hpos)
      simp only [hne0, dite_eq_right, not_false_eq_true]
      congr 1
      apply Fin.ext
      simp
      omega
  · dsimp only
    rw [← hlin]
    have hi_lt : p.length - 1 - j.1 < p.length := by omega
    have hlab := labelAt_decodeLine b hp T B A0 (p.length - 1 - j.1) (by omega)
    rw [hlab]
    simp only [decodeZ]
    rw [dite_eq_left hi_lt]
    have hidx : p.get ⟨p.length - 1 - (p.length - 1 - j.1), by omega⟩ = p.get j := by
      congr 1
      apply Fin.ext
      simp
      omega
    rw [hidx, Int.toNat_natCast]

private lemma isAvoidingFirstHit_decodeLine (b : ℕ) {p : List ℕ} (hp : ValidStatePath b p)
    (T B : Fin p.length → IncrementTree) (A0 : IncrementTree)
    (hB : ∀ i : Fin p.length, (B i).AllPos (decodeZ p (Fin.castSucc i))) :
    IsAvoidingFirstHit (b : ℤ) (decodeLine p T B A0) := by
  have hpos := hp.length_pos
  have hlen : (decodeLine p T B A0).length = p.length := by simp [decodeLine]
  have hlabel (i : ℕ) (hi : i ≤ p.length) :
      labelAt (decodeLine p T B A0) (b : ℤ) i = decodeZ p ⟨i, by omega⟩ :=
    labelAt_decodeLine b hp T B A0 i hi
  have hfirst : IsFirstHit (decodeLine p T B A0) (b : ℤ) := by
    rw [isFirstHit_iff_labelAt]
    constructor
    · intro i
      have hi_lt : i.1 < p.length := by simpa [hlen] using i.2
      have hlab := hlabel i.1 (by omega)
      have hcast : (⟨i.1, by omega⟩ : Fin (p.length + 1)) = Fin.castSucc ⟨i.1, hi_lt⟩ := by
        apply Fin.ext
        simp
      have hlab' : labelAt (decodeLine p T B A0) (b : ℤ) i.1 =
          decodeZ p (Fin.castSucc ⟨i.1, hi_lt⟩) := by
        rw [hlab, hcast]
      constructor
      · rw [hlab']
        exact hp.decodeZ_pos ⟨i.1, hi_lt⟩
      · rw [hlab']
        let i' : Fin p.length := ⟨i.1, hi_lt⟩
        have hget := decodeLine_get p T B A0 i' (by simp [decodeLine])
        have hget' : (decodeLine p T B A0).get i =
            { before := B i', incr := decodeIncs p i', after := decodeAfter p T A0 i' } := by
          change (decodeLine p T B A0).get ⟨i.1, by simpa [decodeLine] using hi_lt⟩ = _
          exact hget
        rw [hget']
        exact hB i'
    · have hlab := hlabel p.length (by omega)
      rw [hlen, hlab]
      exact decodeZ_last p (by omega)
  refine ⟨hfirst, ?_⟩
  cases hl : decodeLine p T B A0 with
  | nil => simp
  | cons a l' =>
    have hlen' : l'.length = p.length - 1 := by
      have h := congrArg List.length hl
      simp [hlen] at h
      omega
    apply AvoidsLabel.of_labelAt_ne
    intro i hi
    have hi1_lt : i + 1 < p.length := by omega
    have hi1 : i + 1 ≤ p.length := by omega
    have heq : labelAt l' (b + a.incr) i = labelAt (decodeLine p T B A0) (b : ℤ) (i + 1) := by
      rw [hl]
      simp [labelAt_cons]
    rw [heq]
    have hlab := hlabel (i + 1) hi1
    have hcast : (⟨i + 1, by omega⟩ : Fin (p.length + 1)) =
        Fin.castSucc ⟨i + 1, hi1_lt⟩ := by
      apply Fin.ext
      simp
    rw [hlab, hcast]
    simp only [decodeZ, Fin.val_castSucc]
    rw [dite_eq_left hi1_lt]
    have hj_lt : p.length - 1 - (i + 1) < p.length := by omega
    have hj_pred : p.length - 1 - (i + 1) + 1 < p.length := by omega
    have hne := IsFirstVisit.get_ne_of_lt_pred hp.2.1 (p.length - 1 - (i + 1)) hj_lt hj_pred
    exact_mod_cast hne

private lemma int_toNat_pos {z : ℤ} (hz : 0 < z) : 0 < z.toNat := by
  have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz)
  omega

private lemma signOfDiff_signType (ε : SignType) : signOfDiff (ε : ℤ) = ε := by
  cases ε <;> simp [signOfDiff]

private lemma isFirstVisit_of_getLast_ne {b i : ℕ} {p : List ℕ} (hne : p ≠ [])
    (hib : i ≠ b) (hlast : p.getLast? = some b)
    (hprev : ∀ j ∈ p.dropLast, j ≠ b) : IsFirstVisit b i p := by
  induction p generalizing i with
  | nil => contradiction
  | cons a l ih =>
    rw [IsFirstVisit]
    refine ⟨hib, ?_⟩
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      simp [IsFirstVisit, hlast]
    | cons c l =>
      have hlast' : (c :: l).getLast? = some b := by simpa using hlast
      have hprev' : ∀ j ∈ (c :: l).dropLast, j ≠ b := by
        intro j hj
        apply hprev j
        rw [List.dropLast_cons_of_ne_nil (by simp)]
        exact List.mem_cons_of_mem a hj
      have ha_ne : a ≠ b := by
        apply hprev a
        simp
      exact ih (by simp) ha_ne hlast' hprev'

private lemma get_map_snd_ascent {l : List SpineStep} {x : ℤ} {R : IncrementTree}
    (k : ℕ) (hk : k < l.length) :
    ((ascent l x R).map Prod.snd)[k]'(by simp [ascent_length]; exact hk) =
      (labelAt l x (l.length - 1 - k)).toNat := by
  simp only [List.getElem_map, ascent_eq_ofFn_list, List.getElem_ofFn]

private lemma decodeZ_eq_labelAt_of_avoiding {b : ℕ} {l : List SpineStep} {R : IncrementTree}
    (_hb : 1 ≤ b) (hl : IsAvoidingFirstHit (b : ℤ) l)
    {p : List ℕ} (hp : p = (ascent l (b : ℤ) R).map Prod.snd)
    (j : ℕ) (hj : j ≤ p.length) :
    decodeZ p ⟨j, by omega⟩ = labelAt l (b : ℤ) j := by
  subst p
  have hlen : ((ascent l (b : ℤ) R).map Prod.snd).length = l.length := by
    simp [ascent_length]
  rcases lt_or_eq_of_le hj with hlt | heq
  · have hlt_l : j < l.length := by omega
    have hval : decodeZ ((ascent l (b : ℤ) R).map Prod.snd) ⟨j, by omega⟩ =
        (((ascent l (b : ℤ) R).map Prod.snd).get
          ⟨((ascent l (b : ℤ) R).map Prod.snd).length - 1 - j, by omega⟩ : ℤ) := by
      simp only [decodeZ]
      rw [dite_eq_left (by omega)]
    rw [hval]
    have hget : ((ascent l (b : ℤ) R).map Prod.snd).get
        ⟨((ascent l (b : ℤ) R).map Prod.snd).length - 1 - j, by omega⟩ =
        (labelAt l (b : ℤ) j).toNat := by
      have hk : ((ascent l (b : ℤ) R).map Prod.snd).length - 1 - j < l.length := by omega
      change ((ascent l (b : ℤ) R).map Prod.snd)[
        ((ascent l (b : ℤ) R).map Prod.snd).length - 1 - j]'
          (by rw [List.length_map, ascent_length]; omega) = _
      rw [get_map_snd_ascent (l := l) (x := (b : ℤ)) (R := R)
        (((ascent l (b : ℤ) R).map Prod.snd).length - 1 - j) hk]
      have hsub : l.length - 1 -
          (((ascent l (b : ℤ) R).map Prod.snd).length - 1 - j) = j := by omega
      rw [hsub]
    rw [hget]
    exact Int.toNat_of_nonneg (le_of_lt (hl.1.labelAt_pos j hlt_l))
  · subst heq
    rw [decodeZ_last _ (by omega), hlen]
    exact hl.1.labelAt_length_zero.symm

private lemma avoiding_validStatePath (b : ℕ) (hb : 1 ≤ b) {l : List SpineStep} {R : IncrementTree}
    (hl : IsAvoidingFirstHit (b : ℤ) l) :
    ValidStatePath b ((ascent l (b : ℤ) R).map Prod.snd) := by
  set p := (ascent l (b : ℤ) R).map Prod.snd with hp
  have hlast := map_snd_ascent_avoiding b l R hb hl
  have hlast' : p.getLast? = some b := by simpa [hp] using hlast.1
  have hprev' : ∀ j ∈ p.dropLast, j ≠ b := by simpa [hp] using hlast.2
  have hlen : p.length = l.length := by rw [hp]; simp [ascent_length]
  have hne : p ≠ [] := by
    intro hnil
    have := hlast'
    rw [hnil] at this
    simp at this
  refine ⟨by omega, isFirstVisit_of_getLast_ne hne (by omega) hlast' hprev', ?_, ?_⟩
  · intro s hs
    rw [hp, map_snd_ascent] at hs
    simp only [List.mem_ofFn] at hs
    rcases hs with ⟨j, rfl⟩
    apply int_toNat_pos
    exact hl.1.labelAt_pos (l.length - 1 - j.1) (by omega)
  · intro i
    have hi_lt : i.1 < l.length := by omega
    have h1 := decodeZ_eq_labelAt_of_avoiding hb hl hp i.1 (by omega)
    have h2 := decodeZ_eq_labelAt_of_avoiding hb hl hp (i.1 + 1) (by omega)
    have hsucc : (⟨i.1 + 1, by omega⟩ : Fin (p.length + 1)) = i.succ := by
      apply Fin.ext; simp
    have hcast : (⟨i.1, by omega⟩ : Fin (p.length + 1)) = Fin.castSucc i := by
      apply Fin.ext; simp
    rw [← hsucc, ← hcast, h1, h2, labelAt_succ l (b : ℤ) hi_lt]
    have hdiff : labelAt l (b : ℤ) i.1 + (l.get ⟨i.1, hi_lt⟩).incr - labelAt l (b : ℤ) i.1 =
        (l.get ⟨i.1, hi_lt⟩).incr := by ring
    rw [hdiff]
    have hstep : (l.get ⟨i.1, hi_lt⟩).incr = SignType.neg ∨
        (l.get ⟨i.1, hi_lt⟩).incr = SignType.zero ∨
        (l.get ⟨i.1, hi_lt⟩).incr = SignType.pos := by
      cases (l.get ⟨i.1, hi_lt⟩).incr <;> simp
    rcases hstep with h | h | h <;> rw [h] <;> simp

private lemma avoiding_length_pos {b : ℕ} {l : List SpineStep}
    (hb : 1 ≤ b) (hl : IsAvoidingFirstHit (b : ℤ) l) : 0 < l.length := by
  have hne : l ≠ [] := by
    intro hnil
    have := hl.1
    rw [hnil] at this
    simp only [IsFirstHit] at this
    omega
  exact List.length_pos_of_ne_nil hne

private lemma get_ascent_eq_ofFn {l : List SpineStep} {x : ℤ} {R : IncrementTree}
    (k : ℕ) (hk : k < l.length) :
    (ascent l x R)[k]'(by rw [ascent_length]; exact hk) =
      (if h : k = 0 then R else (l.get ⟨l.length - k, by omega⟩).after,
        (labelAt l x (l.length - 1 - k)).toNat) := by
  simp only [ascent_eq_ofFn_list, List.getElem_ofFn]

private lemma exists_decodeLine_of_avoiding (b : ℕ) (hb : 1 ≤ b)
    {l : List SpineStep} {R : IncrementTree}
    (hl : IsAvoidingFirstHit (b : ℤ) l) :
    ∃ (p : List ℕ) (hp : ValidStatePath b p) (T B : Fin p.length → IncrementTree)
      (A0 : IncrementTree),
      (∀ i : Fin p.length, (B i).AllPos (decodeZ p (Fin.castSucc i))) ∧
      ascent l (b : ℤ) R = decList p T ∧ T ⟨0, hp.length_pos⟩ = R ∧
      l = decodeLine p T B A0 := by
  let p := (ascent l (b : ℤ) R).map Prod.snd
  have hp : ValidStatePath b p := avoiding_validStatePath b hb hl
  have hlen : p.length = l.length := by simp [p, ascent_length]
  have hp_eq : p = (ascent l (b : ℤ) R).map Prod.snd := rfl
  have hposl : 0 < l.length := avoiding_length_pos hb hl
  have hpos_p : 0 < p.length := by omega
  let T : Fin p.length → IncrementTree := fun i =>
    ((ascent l (b : ℤ) R)[i.1]'(by rw [ascent_length]; omega)).1
  let B : Fin p.length → IncrementTree := fun i =>
    (l.get ⟨i.1, by omega⟩).before
  let A0 : IncrementTree := (l.get ⟨0, hposl⟩).after
  refine ⟨p, hp, T, B, A0, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : i.1 < l.length := by omega
    have hfirst := (isFirstHit_iff_labelAt l (b : ℤ)).1 hl.1
    have hbefore := (hfirst.1 ⟨i.1, hi⟩).2
    have hz := decodeZ_eq_labelAt_of_avoiding hb hl hp_eq i.1 (by omega)
    have hcast : (⟨i.1, by omega⟩ : Fin (p.length + 1)) = Fin.castSucc i := by
      apply Fin.ext; simp
    have hBi : B i = (l.get ⟨i.1, hi⟩).before := by
      dsimp only [B]
    rw [hBi, ← hcast, hz]
    exact hbefore
  · apply List.ext_get
    · simp [decList, hlen, ascent_length]
    · intro n h1 h2
      have h1l : n < l.length := by simpa [ascent_length] using h1
      have hn_p : n < p.length := by omega
      let i : Fin p.length := ⟨n, hn_p⟩
      have hgetT : T i = ((ascent l (b : ℤ) R).get ⟨n, h1⟩).1 := by
        dsimp only [T]
        congr 1
      have hgetP : p.get i = ((ascent l (b : ℤ) R).get ⟨n, h1⟩).2 := by
        have hA : ((ascent l (b : ℤ) R).get ⟨n, h1⟩).2 =
            (labelAt l (b : ℤ) (l.length - 1 - n)).toNat := by
          change ((ascent l (b : ℤ) R)[n]'(by rw [ascent_length]; exact h1l)).2 = _
          rw [get_ascent_eq_ofFn (l := l) (x := (b : ℤ)) (R := R) n h1l]
        rw [hA]
        have hB := get_map_snd_ascent (l := l) (x := (b : ℤ)) (R := R) n h1l
        dsimp only [p]
        change ((ascent l (b : ℤ) R).map Prod.snd)[n]'
          (by rw [List.length_map, ascent_length]; exact h1l) = _
        rw [hB]
      have hdecl : (decList p T).get ⟨n, h2⟩ = (T i, p.get i) := by
        have hidx : (⟨n, h2⟩ : Fin (decList p T).length) =
            ⟨i.1, by simp [decList]⟩ := by
          apply Fin.ext; simp [i]
        rw [hidx]
        exact decList_get p T i
      rw [hdecl, hgetT, hgetP]
  · have h0 : T ⟨0, hpos_p⟩ =
        ((ascent l (b : ℤ) R).get ⟨0, by rw [ascent_length]; omega⟩).1 := by
      dsimp only [T]
      congr 1
    rw [h0]
    change ((ascent l (b : ℤ) R)[0]'(by rw [ascent_length]; exact hposl)).1 = R
    rw [get_ascent_eq_ofFn (l := l) (x := (b : ℤ)) (R := R) 0 hposl]
    simp
  · apply List.ext_get
    · simp [decodeLine, hlen]
    · intro n h1 h2
      have hn_p : n < p.length := by omega
      let i : Fin p.length := ⟨n, hn_p⟩
      have hget := decodeLine_get p T B A0 i (hi := by simp [decodeLine])
      have hget2 : (decodeLine p T B A0).get ⟨n, h2⟩ =
          { before := B i, incr := decodeIncs p i, after := decodeAfter p T A0 i } := by
        have hidx : (⟨n, h2⟩ : Fin (decodeLine p T B A0).length) =
            ⟨i.1, by simp [decodeLine]⟩ := by
          apply Fin.ext; simp [i]
        rw [hidx]
        exact hget
      rw [hget2]
      rcases hstep : l.get ⟨n, h1⟩ with ⟨Bl, εl, Al⟩
      have hget_l : l.get ⟨i.1, by omega⟩ = { before := Bl, incr := εl, after := Al } := by
        have hidx : (⟨i.1, by omega⟩ : Fin l.length) = ⟨n, h1⟩ := by
          apply Fin.ext; simp [i]
        rw [hidx, hstep]
      have hbefore : B i = Bl := by
        dsimp only [B]
        rw [hget_l]
      have hincr : decodeIncs p i = εl := by
        simp only [decodeIncs]
        have h1z := decodeZ_eq_labelAt_of_avoiding hb hl hp_eq n (by omega)
        have h2z := decodeZ_eq_labelAt_of_avoiding hb hl hp_eq (n + 1) (by omega)
        have hsucc : (⟨n + 1, by omega⟩ : Fin (p.length + 1)) = i.succ := by
          apply Fin.ext; simp [i]
        have hcast : (⟨n, by omega⟩ : Fin (p.length + 1)) = Fin.castSucc i := by
          apply Fin.ext; simp [i]
        rw [← hsucc, ← hcast, h1z, h2z]
        have hls := labelAt_succ l (b : ℤ) (i := n) h1
        rw [hls]
        have hdiff : labelAt l (b : ℤ) n + (l.get ⟨n, h1⟩).incr - labelAt l (b : ℤ) n =
            (l.get ⟨n, h1⟩).incr := by ring
        rw [hdiff, hstep, signOfDiff_signType]
      have hafter : decodeAfter p T A0 i = Al := by
        by_cases hn : n = 0
        · have hi0 : i.1 = 0 := by simp [i, hn]
          have hdec : decodeAfter p T A0 i = A0 := by
            unfold decodeAfter
            rw [dite_eq_left hi0]
          rw [hdec]
          have hidx : (⟨0, hposl⟩ : Fin l.length) = ⟨n, h1⟩ := by
            apply Fin.ext; simp [hn]
          have hget0 : l.get ⟨0, hposl⟩ = { before := Bl, incr := εl, after := Al } := by
            rw [hidx, hstep]
          change (l.get ⟨0, hposl⟩).after = Al
          rw [hget0]
        · have hi_ne : i.1 ≠ 0 := hn
          have hdec : decodeAfter p T A0 i = T ⟨p.length - n, by omega⟩ := by
            unfold decodeAfter
            rw [dite_eq_right hi_ne]
          rw [hdec]
          have hk : p.length - n < l.length := by omega
          have hTval : T ⟨p.length - n, by omega⟩ =
              ((ascent l (b : ℤ) R)[p.length - n]'(by rw [ascent_length]; omega)).1 := by
            dsimp only [T]
          rw [hTval, get_ascent_eq_ofFn (l := l) (x := (b : ℤ)) (R := R) (p.length - n) hk]
          have hne0 : ¬ (p.length - n) = 0 := by omega
          rw [dite_eq_right hne0]
          have hidx : (⟨l.length - (p.length - n), by omega⟩ : Fin l.length) = ⟨n, h1⟩ := by
            apply Fin.ext
            simp
            omega
          rw [hidx, hstep]
      rw [hbefore, hincr, hafter]

private lemma decList_map_snd (p : List ℕ) (T : Fin p.length → IncrementTree) :
    (decList p T).map Prod.snd = p := by
  unfold decList
  rw [List.map_ofFn]
  have h : (Prod.snd ∘ fun i : Fin p.length => (T i, p.get i)) = p.get := by
    funext i
    simp
  rw [h, List.ofFn_get]

private noncomputable def avoidToSource (b : ℕ) :
    (Σ p : {p : List ℕ // ValidStatePath b p},
      (Fin p.1.length → IncrementTree) ×
      ({B : Fin p.1.length → IncrementTree //
        ∀ i : Fin p.1.length, (B i).AllPos (decodeZ p.1 (Fin.castSucc i))} × IncrementTree)) →
    {u : List SpineStep × IncrementTree // IsAvoidingFirstHit (b : ℤ) u.1} := by
  intro x
  rcases x with ⟨⟨p, hp⟩, T, ⟨B, hB⟩, A0⟩
  exact ⟨(decodeLine p T B A0, T ⟨0, hp.length_pos⟩),
    isAvoidingFirstHit_decodeLine b hp T B A0 hB⟩

private lemma avoidToSource_injective (b : ℕ) : Function.Injective (avoidToSource b) := by
  intro x y hxy
  rcases x with ⟨⟨p, hp⟩, T, ⟨B, hB⟩, A0⟩
  rcases y with ⟨⟨p', hp'⟩, T', ⟨B', hB'⟩, A0'⟩
  simp only [avoidToSource] at hxy
  have hline : decodeLine p T B A0 = decodeLine p' T' B' A0' :=
    congrArg (fun u : {u : List SpineStep × IncrementTree //
        IsAvoidingFirstHit (b : ℤ) u.1} => u.1.1) hxy
  have hR : T ⟨0, hp.length_pos⟩ = T' ⟨0, hp'.length_pos⟩ :=
    congrArg (fun u : {u : List SpineStep × IncrementTree //
        IsAvoidingFirstHit (b : ℤ) u.1} => u.1.2) hxy
  have hasc : decList p T = decList p' T' := by
    have h := congrArg (fun l => ascent l (b : ℤ) (T ⟨0, hp.length_pos⟩)) hline
    rw [ascent_decodeLine b hp T B A0] at h
    rw [hR, ascent_decodeLine b hp' T' B' A0'] at h
    exact h
  have hp_eq : p = p' := by
    have h := congrArg (List.map Prod.snd) hasc
    simpa [decList_map_snd] using h
  have hsub : (⟨p, hp⟩ : {p : List ℕ // ValidStatePath b p}) = ⟨p', hp'⟩ := Subtype.ext hp_eq
  cases hsub
  have hT : T = T' := by
    funext i
    let i' : Fin p.length := ⟨i.1, i.2⟩
    simpa using decList_get_eq hasc i'
  cases hT
  have hB_eq : B = B' := by
    funext i
    let i' : Fin p.length := ⟨i.1, i.2⟩
    simpa using (decodeLine_fields_eq hline i').1
  have hA0 : A0 = A0' := by
    let i0 : Fin p.length := ⟨0, hp.length_pos⟩
    simpa [decodeAfter, i0] using (decodeLine_fields_eq hline i0).2
  cases hB_eq
  cases hA0
  rfl

private lemma avoidToSource_surjective (b : ℕ) (hb : 1 ≤ b) :
    Function.Surjective (avoidToSource b) := by
  intro u
  rcases u with ⟨⟨l, R⟩, hl⟩
  obtain ⟨p, hp, T, B, A0, hB, hascent, hR, hline⟩ :=
    exists_decodeLine_of_avoiding b hb hl
  refine ⟨⟨⟨p, hp⟩, T, ⟨B, hB⟩, A0⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hline.symm
  · exact hR

private noncomputable def avoidEquiv (b : ℕ) (hb : 1 ≤ b) :
    (Σ p : {p : List ℕ // ValidStatePath b p},
      (Fin p.1.length → IncrementTree) ×
      ({B : Fin p.1.length → IncrementTree //
        ∀ i : Fin p.1.length, (B i).AllPos (decodeZ p.1 (Fin.castSucc i))} × IncrementTree)) ≃
    {u : List SpineStep × IncrementTree // IsAvoidingFirstHit (b : ℤ) u.1} :=
  Equiv.ofBijective (avoidToSource b) ⟨avoidToSource_injective b, avoidToSource_surjective b hb⟩

private lemma prod_decodeAfter_weight {p : List ℕ} (hp : 0 < p.length)
    (T : Fin p.length → IncrementTree) (A0 : IncrementTree) :
    (T ⟨0, hp⟩).weight * (∏ i : Fin p.length, (decodeAfter p T A0 i).weight) =
      A0.weight * ∏ j : Fin p.length, (T j).weight := by
  let z0 : Fin p.length := ⟨0, hp⟩
  have hprod : (∏ i ∈ Finset.univ.erase z0, (decodeAfter p T A0 i).weight) =
      ∏ j ∈ Finset.univ.erase z0, (T j).weight := by
    refine Finset.prod_bij (fun i hi => (⟨p.length - i.1, by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have hi0 : i.1 ≠ 0 := by
        intro h0
        apply hi
        apply Fin.ext
        simp [z0, h0]
      omega⟩ : Fin p.length)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hEq
      have hi0 : i.1 ≠ 0 := by
        intro h0
        apply hi
        apply Fin.ext
        simp [z0, h0]
      have h1 : p.length - i.1 = 0 := by
        have := congrArg Fin.val hEq
        simpa [z0] using this
      omega
    · intro i hi j hj hij
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi hj
      have := congrArg Fin.val hij
      simp at this
      apply Fin.ext
      omega
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have hj0 : j.1 ≠ 0 := by
        intro h0
        apply hj
        apply Fin.ext
        simp [z0, h0]
      refine ⟨⟨p.length - j.1, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have h1 : p.length - j.1 = 0 := by
          have := congrArg Fin.val hEq
          simpa [z0] using this
        omega
      · apply Fin.ext
        simp
        omega
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have hi0 : i.1 ≠ 0 := by
        intro h0
        apply hi
        apply Fin.ext
        simp [z0, h0]
      unfold decodeAfter
      rw [dite_eq_right hi0]
  have h0 : decodeAfter p T A0 z0 = A0 := by
    unfold decodeAfter
    rw [dite_eq_left rfl]
  have hprod_D : (∏ i : Fin p.length, (decodeAfter p T A0 i).weight) =
      A0.weight * ∏ j ∈ Finset.univ.erase z0, (T j).weight := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => (decodeAfter p T A0 i).weight) (Finset.mem_univ z0)]
    rw [h0, hprod]
  have hprod_T : (∏ j : Fin p.length, (T j).weight) =
      (T z0).weight * ∏ j ∈ Finset.univ.erase z0, (T j).weight :=
    (Finset.mul_prod_erase Finset.univ (fun j => (T j).weight) (Finset.mem_univ z0)).symm
  calc
    (T ⟨0, hp⟩).weight * (∏ i : Fin p.length, (decodeAfter p T A0 i).weight)
        = (T ⟨0, hp⟩).weight * (A0.weight * ∏ j ∈ Finset.univ.erase z0, (T j).weight) := by
          rw [hprod_D]
    _ = A0.weight * ((T z0).weight * ∏ j ∈ Finset.univ.erase z0, (T j).weight) := by
          ring
    _ = A0.weight * ∏ j : Fin p.length, (T j).weight := by
          rw [hprod_T]

private lemma tsum_allPos_prod (m : ℕ) (z : Fin m → ℕ) :
    (∑' B : Fin m → IncrementTree,
      if ∀ i, (B i).AllPos (z i : ℤ) then ∏ i, (B i).weight else 0) =
    ∏ i, ENNReal.ofReal (posProb (z i)) := by
  induction m with
  | zero =>
    rw [tsum_eq_single (fun i : Fin 0 => i.elim0)]
    · simp
    · intro T hT
      exfalso
      apply hT
      funext i
      exact i.elim0
  | succ m ih =>
    let e : (IncrementTree × (Fin m → IncrementTree)) ≃ (Fin (m + 1) → IncrementTree) :=
      Fin.consEquiv (fun _ : Fin (m + 1) => IncrementTree)
    rw [← e.tsum_eq]
    rw [ENNReal.tsum_prod']
    have hval (p : IncrementTree × (Fin m → IncrementTree)) :
        (if ∀ i : Fin (m + 1), ((e p) i).AllPos (z i : ℤ) then
          ∏ i : Fin (m + 1), ((e p) i).weight else 0) =
        (if p.1.AllPos (z 0 : ℤ) then p.1.weight else 0) *
          (if ∀ i : Fin m, (p.2 i).AllPos (z i.succ : ℤ) then
            ∏ i : Fin m, (p.2 i).weight else 0) := by
      rcases p with ⟨x, U⟩
      let B : Fin (m + 1) → IncrementTree := Fin.cons x U
      have he : e (x, U) = B := rfl
      rw [he]
      have hprod : (∏ i : Fin (m + 1), (B i).weight) =
          x.weight * ∏ i : Fin m, (U i).weight := by
        dsimp only [B]
        rw [Fin.prod_univ_succ]
        simp
      by_cases hx : x.AllPos (z 0 : ℤ)
      · by_cases hU : ∀ i : Fin m, (U i).AllPos (z i.succ : ℤ)
        · have hall : ∀ i : Fin (m + 1), (B i).AllPos (z i : ℤ) := by
            intro i
            refine Fin.cases ?_ ?_ i
            · simpa [B] using hx
            · intro j; simpa [B] using hU j
          simp [hall, hx, hU, hprod]
        · have hall : ¬ ∀ i : Fin (m + 1), (B i).AllPos (z i : ℤ) := by
            intro h
            apply hU
            intro j
            simpa [B] using h j.succ
          simp [hall, hx, hU]
      · have hall : ¬ ∀ i : Fin (m + 1), (B i).AllPos (z i : ℤ) := by
          intro h
          exact hx (by simpa [B] using h 0)
        simp [hall, hx]
    simp_rw [hval]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
    have h1 : (∑' x : IncrementTree, if x.AllPos (z 0 : ℤ) then x.weight else 0) =
        ENNReal.ofReal (posProb (z 0)) := by
      simpa [posProb] using IncrementTree.tsum_weight_allPos (z 0)
    have h2 : (∑' U : Fin m → IncrementTree,
        if ∀ i : Fin m, (U i).AllPos (z i.succ : ℤ) then ∏ i : Fin m, (U i).weight else 0) =
        ∏ i : Fin m, ENNReal.ofReal (posProb (z i.succ)) :=
      ih (fun i : Fin m => z i.succ)
    rw [h1, h2, Fin.prod_univ_succ]

private lemma lineW_decodeLine (p : List ℕ) (T B : Fin p.length → IncrementTree)
    (A0 : IncrementTree) :
    lineW (decodeLine p T B A0) =
      (∏ _ : Fin p.length, 3⁻¹) * (∏ i, (B i).weight) *
        (∏ i, (decodeAfter p T A0 i).weight) := by
  unfold lineW decodeLine
  rw [List.map_ofFn, Fin.prod_ofFn]
  simp only [Function.comp_def, stepW]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

private lemma tsum_subtype_allPos_prod (m : ℕ) (z : Fin m → ℕ) :
    (∑' B : {B : Fin m → IncrementTree // ∀ i, (B i).AllPos (z i : ℤ)}, ∏ i, (B.1 i).weight) =
    ∏ i, ENNReal.ofReal (posProb (z i)) := by
  rw [← tsum_allPos_prod m z]
  let f : (Fin m → IncrementTree) → ℝ≥0∞ := fun B =>
    if ∀ i, (B i).AllPos (z i : ℤ) then ∏ i, (B i).weight else 0
  have h : (∑' B : {B : Fin m → IncrementTree //
      ∀ i, (B i).AllPos (z i : ℤ)}, f B.1) = ∑' B, f B := by
    apply Function.Injective.tsum_eq (g := Subtype.val) Subtype.val_injective
    intro B hB
    by_cases hpos : ∀ i, (B i).AllPos (z i : ℤ)
    · exact ⟨⟨B, hpos⟩, rfl⟩
    · exfalso
      apply hB
      simp [f, hpos]
  rw [← h]
  apply tsum_congr
  intro B
  simp [f, B.2]

private lemma tsum_target_inner (b : ℕ) {p : List ℕ} (hp : ValidStatePath b p)
    (F : List (IncrementTree × ℕ) → ℝ≥0∞) :
    (∑' y : (Fin p.length → IncrementTree) ×
        ({B : Fin p.length → IncrementTree //
          ∀ i : Fin p.length, (B i).AllPos (decodeZ p (Fin.castSucc i))} × IncrementTree),
      lineW (decodeLine p y.1 y.2.1.1 y.2.2) * (y.1 ⟨0, hp.length_pos⟩).weight *
        F (decList p y.1)) =
    (∏ i : Fin p.length, 3⁻¹ * ENNReal.ofReal (posProb (decodeZ p (Fin.castSucc i)).toNat)) *
      ∑' T : Fin p.length → IncrementTree, (∏ j, (T j).weight) * F (decList p T) := by
  rw [ENNReal.tsum_prod']
  have hinner (T : Fin p.length → IncrementTree) :
      (∑' y : {B : Fin p.length → IncrementTree //
          ∀ i : Fin p.length, (B i).AllPos (decodeZ p (Fin.castSucc i))} × IncrementTree,
        lineW (decodeLine p T y.1.1 y.2) * (T ⟨0, hp.length_pos⟩).weight *
          F (decList p T)) =
      (∏ i : Fin p.length, 3⁻¹ * ENNReal.ofReal (posProb (decodeZ p (Fin.castSucc i)).toNat)) *
        (∏ j, (T j).weight) * F (decList p T) := by
    rw [ENNReal.tsum_prod']
    have hA (B : {B : Fin p.length → IncrementTree //
        ∀ i : Fin p.length, (B i).AllPos (decodeZ p (Fin.castSucc i))}) :
        (∑' A0 : IncrementTree,
          lineW (decodeLine p T B.1 A0) * (T ⟨0, hp.length_pos⟩).weight * F (decList p T)) =
        (∏ _ : Fin p.length, 3⁻¹) * (∏ i, (B.1 i).weight) * (∏ j, (T j).weight) *
          F (decList p T) := by
      have hterm : ∀ A0 : IncrementTree,
          lineW (decodeLine p T B.1 A0) * (T ⟨0, hp.length_pos⟩).weight * F (decList p T) =
          ((∏ _ : Fin p.length, 3⁻¹) * (∏ i, (B.1 i).weight)) *
            ((A0.weight * (∏ j, (T j).weight)) * F (decList p T)) := by
        intro A0
        rw [lineW_decodeLine, ← prod_decodeAfter_weight hp.length_pos T A0]
        ring
      simp_rw [hterm]
      simp_rw [ENNReal.tsum_mul_left, mul_assoc]
      rw [ENNReal.tsum_mul_right, IncrementTree.tsum_weight, one_mul]
    simp_rw [hA]
    simp_rw [mul_assoc]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
    have hz : ∀ i, ((decodeZ p (Fin.castSucc i)).toNat : ℤ) = decodeZ p (Fin.castSucc i) :=
      fun i => Int.toNat_of_nonneg (le_of_lt (hp.decodeZ_pos i))
    have hEq : ∀ B : Fin p.length → IncrementTree,
        (∀ i, (B i).AllPos (decodeZ p (Fin.castSucc i))) ↔
        (∀ i, (B i).AllPos ((decodeZ p (Fin.castSucc i)).toNat : ℤ)) := by
      intro B
      constructor <;> intro h i <;> simpa [hz i] using h i
    let eB : {B : Fin p.length → IncrementTree // ∀ i, (B i).AllPos (decodeZ p (Fin.castSucc i))} ≃
        {B : Fin p.length → IncrementTree //
          ∀ i, (B i).AllPos ((decodeZ p (Fin.castSucc i)).toNat : ℤ)} :=
      Equiv.subtypeEquivRight hEq
    have hBsum : (∑' B : {B : Fin p.length → IncrementTree //
          ∀ i, (B i).AllPos (decodeZ p (Fin.castSucc i))},
        ∏ i, (B.1 i).weight) =
        ∏ i, ENNReal.ofReal (posProb (decodeZ p (Fin.castSucc i)).toNat) := by
      have h := tsum_subtype_allPos_prod p.length (fun i => (decodeZ p (Fin.castSucc i)).toNat)
      rw [← eB.symm.tsum_eq (fun B => ∏ i, (B.1 i).weight)]
      simpa [eB] using h
    rw [hBsum, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [hinner]
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left]

private noncomputable def avoidSum (b : ℕ) (F : List (IncrementTree × ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' u : List SpineStep × IncrementTree,
    if IsAvoidingFirstHit (b : ℤ) u.1 then
      lineW u.1 * u.2.weight * F (ascent u.1 (b : ℤ) u.2) else 0

private lemma avoidSum_eq_sum_valid (b : ℕ) (hb : 1 ≤ b)
    (F : List (IncrementTree × ℕ) → ℝ≥0∞) :
    avoidSum b F =
      ∑' p : List ℕ, if ValidStatePath b p then
        (∏ i : Fin p.length, 3⁻¹ * ENNReal.ofReal (posProb (decodeZ p (Fin.castSucc i)).toNat)) *
        ∑' T : Fin p.length → IncrementTree, (∏ j, (T j).weight) * F (decList p T)
      else 0 := by
  let S : Set (List SpineStep × IncrementTree) := {u | IsAvoidingFirstHit (b : ℤ) u.1}
  let g : (List SpineStep × IncrementTree) → ℝ≥0∞ := fun u =>
    lineW u.1 * u.2.weight * F (ascent u.1 (b : ℤ) u.2)
  have h1 : avoidSum b F = ∑' u : S, g u := by
    rw [avoidSum]
    rw [tsum_subtype S g]
    apply tsum_congr
    intro u
    by_cases h : IsAvoidingFirstHit (b : ℤ) u.1 <;> simp [Set.indicator, S, g, h]
  rw [h1]
  let Source := {u : List SpineStep × IncrementTree // IsAvoidingFirstHit (b : ℤ) u.1}
  have h2 : (∑' u : S, g u) = ∑' u : Source, g u.1 := by
    apply tsum_congr; intro u; rfl
  rw [h2]
  rw [← (avoidEquiv b hb).tsum_eq (fun u : Source => g u.1)]
  rw [ENNReal.tsum_sigma']
  -- Simplify g (avoidEquiv ...) to the inner expression
  have hval (p : {p : List ℕ // ValidStatePath b p})
      (y : (Fin p.1.length → IncrementTree) ×
        ({B : Fin p.1.length → IncrementTree //
              ∀ i, (B i).AllPos (decodeZ p.1 (Fin.castSucc i))} × IncrementTree)) :
      g (↑((avoidEquiv b hb) ⟨p, y⟩)) =
        lineW (decodeLine p.1 y.1 y.2.1.1 y.2.2) * (y.1 ⟨0, p.2.length_pos⟩).weight *
          F (decList p.1 y.1) := by
    rcases p with ⟨p, hp⟩
    rcases y with ⟨T, ⟨B, hB⟩, A0⟩
    change g (↑(avoidToSource b ⟨⟨p, hp⟩, T, ⟨B, hB⟩, A0⟩)) = _
    simp only [avoidToSource, g]
    rw [ascent_decodeLine b hp T B A0]
  have hinner (p : {p : List ℕ // ValidStatePath b p}) :
      (∑' y : (Fin p.1.length → IncrementTree) ×
          ({B : Fin p.1.length → IncrementTree //
              ∀ i, (B i).AllPos (decodeZ p.1 (Fin.castSucc i))} × IncrementTree),
          g (↑((avoidEquiv b hb) ⟨p, y⟩))) =
        (∏ i : Fin p.1.length,
          3⁻¹ * ENNReal.ofReal (posProb (decodeZ p.1 (Fin.castSucc i)).toNat)) *
        ∑' T : Fin p.1.length → IncrementTree, (∏ j, (T j).weight) * F (decList p.1 T) := by
    have hrewrite : (∑' y : (Fin p.1.length → IncrementTree) ×
          ({B : Fin p.1.length → IncrementTree //
              ∀ i, (B i).AllPos (decodeZ p.1 (Fin.castSucc i))} × IncrementTree),
          g (↑((avoidEquiv b hb) ⟨p, y⟩))) =
        ∑' y : (Fin p.1.length → IncrementTree) ×
          ({B : Fin p.1.length → IncrementTree //
              ∀ i, (B i).AllPos (decodeZ p.1 (Fin.castSucc i))} × IncrementTree),
          lineW (decodeLine p.1 y.1 y.2.1.1 y.2.2) * (y.1 ⟨0, p.2.length_pos⟩).weight *
            F (decList p.1 y.1) := by
      apply tsum_congr; intro y; exact hval p y
    rw [hrewrite]
    exact tsum_target_inner b p.2 F
  simp_rw [hinner]
  -- rewrite subtype sum to sum over all p with if
  let Inner : List ℕ → ℝ≥0∞ := fun p =>
    if h : ValidStatePath b p then
      (∏ i : Fin p.length, 3⁻¹ * ENNReal.ofReal (posProb (decodeZ p (Fin.castSucc i)).toNat)) *
      ∑' T : Fin p.length → IncrementTree, (∏ j, (T j).weight) * F (decList p T)
    else 0
  have hleft : (∑' p : {p : List ℕ // ValidStatePath b p},
      (∏ i : Fin p.1.length, 3⁻¹ * ENNReal.ofReal (posProb (decodeZ p.1 (Fin.castSucc i)).toNat)) *
      ∑' T : Fin p.1.length → IncrementTree, (∏ j, (T j).weight) * F (decList p.1 T)) =
      ∑' p : {p : List ℕ // ValidStatePath b p}, Inner p.1 := by
    apply tsum_congr
    intro p
    simp [Inner, p.2]
  rw [hleft]
  change (∑' p : {p : List ℕ // ValidStatePath b p}, Inner p.1) = ∑' p : List ℕ, Inner p
  apply Function.Injective.tsum_eq
    (g := (Subtype.val : {p : List ℕ // ValidStatePath b p} → List ℕ))
    Subtype.val_injective
  intro p hp
  by_cases h : ValidStatePath b p
  · exact ⟨⟨p, h⟩, rfl⟩
  · exfalso
    apply hp
    simp [Inner, h]

private def transitions (a : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | b :: l => (a, b) :: transitions b l

private lemma pathProb_eq_prod_transitions (a : ℕ) :
    ∀ p : List ℕ, pathProb a p =
      ((transitions a p).map fun u => prob u.1 u.2).prod := by
  intro p
  induction p generalizing a with
  | nil => simp [transitions, pathProb]
  | cons b l ih =>
    simp [transitions, pathProb, ih b, List.prod_cons]

private lemma prod_ne_zero_of_ne_zero {l : List ℝ} (h : l.prod ≠ 0) :
    ∀ x ∈ l, x ≠ 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    simp only [List.prod_cons, ne_eq, mul_eq_zero, not_or] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact ih h.2 x hx'

private lemma prob_ne_zero_props {i j : ℕ} (h : prob i j ≠ 0) :
    0 < j ∧ i ≤ j + 1 ∧ j ≤ i + 1 := by
  by_cases hi : i = 0
  · subst hi
    have hj : j = 1 := by
      by_contra hj
      exact h (by simp [prob, hj])
    simp [hj]
  · have hpos : 0 < j := by
      by_contra hj0
      have hj : j = 0 := by omega
      subst hj
      apply h
      by_cases hr : i ≤ 0 + 1 ∧ 0 ≤ i + 1 <;> simp [prob, hi, hr, harmonic]
    have hr : i ≤ j + 1 ∧ j ≤ i + 1 := by
      by_contra hnot
      apply h
      simp [prob, hi, hnot]
    exact ⟨hpos, hr.1, hr.2⟩

private lemma mem_transitions_second {a s : ℕ} :
    ∀ {p : List ℕ}, s ∈ p → ∃ u ∈ transitions a p, u.2 = s := by
  intro p
  induction p generalizing a with
  | nil => intro h; simp at h
  | cons b l ih =>
    intro h
    rcases List.mem_cons.mp h with hsb | h'
    · subst s
      exact ⟨(a, b), List.mem_cons_self, rfl⟩
    · obtain ⟨u, hu, h2⟩ := ih h'
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩

private lemma transition_mem_get {a : ℕ} :
    ∀ (p : List ℕ) (k : ℕ) (hk : k + 1 < p.length),
      (p.get ⟨k, by omega⟩, p.get ⟨k + 1, hk⟩) ∈ transitions a p := by
  intro p
  induction p generalizing a with
  | nil => intro k hk; simp at hk
  | cons b l ih =>
    intro k hk
    cases k with
    | zero =>
      cases l with
      | nil => simp at hk
      | cons c l =>
        simp only [transitions, List.mem_cons]
        right
        left
        apply Prod.ext <;> simp
    | succ k =>
      have hk' : k + 1 < l.length := by simpa using hk
      have h := ih (a := b) k hk'
      simp only [transitions, List.mem_cons]
      right
      convert h using 2 <;> simp

private lemma validStatePath_of_pathProb_ne_zero {b : ℕ} {p : List ℕ} (hb : 0 < b)
    (hfv : IsFirstVisit b 0 p) (hp : pathProb 0 p ≠ 0) :
    ValidStatePath b p := by
  have hprod : ((transitions 0 p).map fun u => prob u.1 u.2).prod ≠ 0 := by
    rwa [← pathProb_eq_prod_transitions]
  have hfac := prod_ne_zero_of_ne_zero hprod
  have htrans : ∀ u ∈ transitions 0 p, prob u.1 u.2 ≠ 0 := by
    intro u hu
    exact hfac (prob u.1 u.2) (List.mem_map.mpr ⟨u, hu, rfl⟩)
  have hdiff_abs : ∀ u ∈ transitions 0 p, |(u.1 : ℤ) - (u.2 : ℤ)| ≤ 1 := by
    intro u hu
    have h := prob_ne_zero_props (htrans u hu)
    rw [abs_le]
    omega
  have hstate_pos : ∀ s ∈ p, 0 < s := by
    intro s hs
    obtain ⟨u, hu, h2⟩ := mem_transitions_second hs
    rw [← h2]
    exact (prob_ne_zero_props (htrans u hu)).1
  have hlen_pos : 0 < p.length := by
    have hne : p ≠ [] := by
      intro hnil
      have := hfv
      rw [hnil] at this
      simp only [IsFirstVisit] at this
      omega
    exact List.length_pos_of_ne_nil hne
  refine ⟨hb, hfv, hstate_pos, ?_⟩
  intro i
  have hi_lt : i.1 < p.length := i.2
  by_cases hmid : i.1 + 1 < p.length
  · have hget1 : decodeZ p i.succ = (p.get ⟨p.length - 1 - (i.1 + 1), by omega⟩ : ℤ) := by
      have hlt : i.succ.1 < p.length := by simpa using hmid
      simp only [decodeZ]
      rw [dite_eq_left hlt]
      simp only [Fin.val_succ]
    have hget0 : decodeZ p (Fin.castSucc i) = (p.get ⟨p.length - 1 - i.1, by omega⟩ : ℤ) := by
      simp only [decodeZ, Fin.val_castSucc]
      rw [dite_eq_left hi_lt]
    rw [hget1, hget0]
    let k := p.length - 2 - i.1
    have hk : k < p.length := by omega
    have hk' : k + 1 < p.length := by omega
    have hmem := transition_mem_get (a := 0) p k hk'
    have hd := hdiff_abs _ hmem
    have h1 : p.get ⟨p.length - 1 - (i.1 + 1), by omega⟩ = p.get ⟨k, hk⟩ := by
      exact congrArg p.get (by apply Fin.ext; dsimp only [k]; omega)
    have h0 : p.get ⟨p.length - 1 - i.1, by omega⟩ = p.get ⟨k + 1, hk'⟩ := by
      exact congrArg p.get (by apply Fin.ext; dsimp only [k]; omega)
    rw [h1, h0]
    rw [abs_le] at hd
    have hval : (p.get ⟨k, hk⟩ : ℤ) - (p.get ⟨k + 1, hk'⟩ : ℤ) = -1 ∨
        (p.get ⟨k, hk⟩ : ℤ) - (p.get ⟨k + 1, hk'⟩ : ℤ) = 0 ∨
        (p.get ⟨k, hk⟩ : ℤ) - (p.get ⟨k + 1, hk'⟩ : ℤ) = 1 := by omega
    rcases hval with h | h | h <;> rw [h] <;> simp
  · have hlast : i.1 = p.length - 1 := by omega
    have hget1 : decodeZ p i.succ = 0 := by
      have hlen : i.1 + 1 = p.length := by omega
      have hsucc : i.succ = ⟨p.length, by omega⟩ := by apply Fin.ext; simp [hlen]
      rw [hsucc, decodeZ_last p (by omega)]
    have hget0 : decodeZ p (Fin.castSucc i) = (p.get ⟨0, by omega⟩ : ℤ) := by
      simp only [decodeZ, Fin.val_castSucc]
      rw [dite_eq_left hi_lt]
      exact congrArg (fun x : Fin p.length => (p.get x : ℤ))
        (by apply Fin.ext; simp; omega)
    rw [hget1, hget0]
    have hmem : (0, p.get ⟨0, by omega⟩) ∈ transitions 0 p := by
      cases p with
      | nil => simp at hi_lt
      | cons c l => simp [transitions]
    have hd := hdiff_abs _ hmem
    have hpos0 := hstate_pos (p.get ⟨0, by omega⟩) (List.get_mem _ _)
    have hval : (p.get ⟨0, by omega⟩ : ℤ) = 1 := by
      rw [abs_le] at hd
      omega
    rw [hval]
    simp

private lemma ValidStatePath.head_eq_one {b : ℕ} {p : List ℕ} (hp : ValidStatePath b p) :
    p.get ⟨0, hp.length_pos⟩ = 1 := by
  have hlen := hp.length_pos
  have hlast : p.length - 1 < p.length := by omega
  let i : Fin p.length := ⟨p.length - 1, hlast⟩
  have hd := hp.2.2.2 i
  have hz1 : decodeZ p i.succ = 0 := by
    have hsucc : i.succ = ⟨p.length, by omega⟩ := by
      apply Fin.ext; simp [i]; omega
    rw [hsucc, decodeZ_last p (by omega)]
  have hz0 : decodeZ p (Fin.castSucc i) = (p.get ⟨0, hlen⟩ : ℤ) := by
    have hcast : Fin.castSucc i = ⟨p.length - 1, by omega⟩ := by
      apply Fin.ext; simp [i]
    rw [hcast]
    simp only [decodeZ]
    rw [dite_eq_left hlast]
    exact congrArg (fun x : Fin p.length => (p.get x : ℤ))
      (by apply Fin.ext; simp)
  rw [hz1, hz0] at hd
  have hpos : (0 : ℤ) < (p.get ⟨0, hlen⟩ : ℤ) := by
    exact_mod_cast hp.2.2.1 _ (List.get_mem _ _)
  rcases hd with h | h | h <;> omega

private lemma ValidStatePath.diff_le_one {b : ℕ} {p : List ℕ} (hp : ValidStatePath b p)
    {i : ℕ} (hi : i + 1 < p.length) :
    p.get ⟨i, by omega⟩ ≤ p.get ⟨i + 1, hi⟩ + 1 ∧
      p.get ⟨i + 1, hi⟩ ≤ p.get ⟨i, by omega⟩ + 1 := by
  let k : Fin p.length := ⟨p.length - 2 - i, by omega⟩
  have hd := hp.2.2.2 k
  have hz1 : decodeZ p (Fin.castSucc k) = (p.get ⟨i + 1, hi⟩ : ℤ) := by
    have hcast : Fin.castSucc k = ⟨p.length - 2 - i, by omega⟩ := by
      apply Fin.ext; simp [k]
    rw [hcast]
    simp only [decodeZ]
    have hcond : p.length - 2 - i < p.length := by omega
    rw [dite_eq_left hcond]
    exact congrArg (fun x : Fin p.length => (p.get x : ℤ))
      (by apply Fin.ext; dsimp only; omega)
  have hz2 : decodeZ p k.succ = (p.get ⟨i, by omega⟩ : ℤ) := by
    have hsucc : k.succ = ⟨p.length - 1 - i, by omega⟩ := by
      apply Fin.ext; simp [k]; omega
    rw [hsucc]
    simp only [decodeZ]
    have hcond : p.length - 1 - i < p.length := by omega
    rw [dite_eq_left hcond]
    exact congrArg (fun x : Fin p.length => (p.get x : ℤ))
      (by apply Fin.ext; dsimp only; omega)
  rw [hz2, hz1] at hd
  rcases hd with h | h | h <;> omega

private lemma ValidStatePath.isChain {b : ℕ} {p : List ℕ} (hp : ValidStatePath b p) :
    p.IsChain fun i j => i ≤ j + 1 ∧ j ≤ i + 1 := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a c l₁ l₂ h
  subst p
  have hlen : l₁.length + 1 < (l₁ ++ a :: c :: l₂).length := by simp
  have ha : (l₁ ++ a :: c :: l₂).get ⟨l₁.length, by omega⟩ = a := by
    simp
  have hc : (l₁ ++ a :: c :: l₂).get ⟨l₁.length + 1, hlen⟩ = c := by
    simp
  have hd := hp.diff_le_one (i := l₁.length) hlen
  rw [ha, hc] at hd
  exact hd

private lemma ValidStatePath.getLast_eq {b : ℕ} {p : List ℕ} (hp : ValidStatePath b p)
    (hne : p ≠ []) : p.getLast hne = b := by
  have hlast : p.getLast? = some b := by
    rcases IsFirstVisit.getLast?_eq hp.2.1 with ⟨hnil, _⟩ | h
    · exact absurd hnil hne
    · exact h
  have h := hlast
  rw [List.getLast?_eq_some_getLast hne] at h
  exact Option.some.inj h

private lemma pathProb_valid {b : ℕ} {p : List ℕ} (hp : ValidStatePath b p) :
    pathProb 0 p = harmonic b / harmonic 1 * ((p.dropLast).map fun i => posProb i / 3).prod := by
  have hlen := hp.length_pos
  have hne : p ≠ [] := List.length_pos_iff.mp hlen
  rcases List.exists_cons_of_ne_nil hne with ⟨s, tail, rfl⟩
  have hs : s = 1 := by
    simpa using ValidStatePath.head_eq_one hp
  subst hs
  have hchain : (1 :: tail).IsChain fun i j => i ≤ j + 1 ∧ j ≤ i + 1 := hp.isChain
  have hpos : ∀ j ∈ tail, 1 ≤ j := by
    intro j hj
    have := hp.2.2.1 j (by simp [hj])
    omega
  have h0 : pathProb 0 (1 :: tail) = pathProb 1 tail := by
    simp [pathProb, prob]
  have h := pathProb_eq 1 (by norm_num) tail hchain hpos
  rw [h0, h, hp.getLast_eq (by simp)]

private lemma decodeZ_castSucc_toNat_list (p : List ℕ) :
    List.ofFn (fun i : Fin p.length => (decodeZ p (Fin.castSucc i)).toNat) = p.reverse := by
  apply List.ext_get
  · simp
  · intro n h1 h2
    have hn : n < p.length := by simpa using h1
    have hleft :
        (List.ofFn (fun i : Fin p.length => (decodeZ p (Fin.castSucc i)).toNat)).get ⟨n, h1⟩ =
        p.get ⟨p.length - 1 - n, by omega⟩ := by
      rw [List.get_ofFn]
      have hidx : (Fin.cast (by simp) ⟨n, h1⟩ : Fin p.length) = ⟨n, hn⟩ := by
        apply Fin.ext; simp
      rw [hidx]
      simp only [decodeZ, Fin.val_castSucc]
      rw [dite_eq_left hn, Int.toNat_natCast]
    have hright : (p.reverse).get ⟨n, h2⟩ = p.get ⟨p.length - 1 - n, by omega⟩ := by
      simp [List.get_eq_getElem, List.getElem_reverse]
    rw [hleft, hright]

private lemma prod_map_reverse {α β : Type*} [CommMonoid β] (f : α → β) (l : List α) :
    (l.reverse.map f).prod = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    rw [ih]
    simp [mul_comm]

private lemma prod_posProb_decodeZ (b : ℕ) {p : List ℕ} (hp : ValidStatePath b p) :
    (∏ i : Fin p.length, posProb (decodeZ p (Fin.castSucc i)).toNat) =
      posProb b * ((p.dropLast).map posProb).prod := by
  rw [← List.prod_ofFn]
  change (List.ofFn fun i : Fin p.length => posProb (decodeZ p (Fin.castSucc i)).toNat).prod = _
  rw [List.ofFn_comp' (f := fun i : Fin p.length => (decodeZ p (Fin.castSucc i)).toNat)
    (g := fun x : ℕ => posProb x)]
  rw [decodeZ_castSucc_toNat_list, prod_map_reverse]
  have hne : p ≠ [] := List.length_pos_iff.mp hp.length_pos
  have hp_last : p.dropLast ++ [b] = p := by
    rw [← hp.getLast_eq hne]
    exact List.dropLast_append_getLast hne
  rw [← hp_last, List.map_append, List.prod_append]
  simp [mul_comm]

private lemma real_prod_ratio (b : ℕ) {p : List ℕ} (hp : ValidStatePath b p) :
    (∏ i : Fin p.length, (posProb (decodeZ p (Fin.castSucc i)).toNat : ℝ) / 3) =
      (harmonic 1 * posProb b / (3 * harmonic b)) * pathProb 0 p := by
  rw [pathProb_valid hp]
  have hdiv : (∏ i : Fin p.length, (posProb (decodeZ p (Fin.castSucc i)).toNat : ℝ) / 3) =
      (∏ i : Fin p.length, (posProb (decodeZ p (Fin.castSucc i)).toNat : ℝ)) / 3 ^ p.length := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdiv, prod_posProb_decodeZ b hp]
  have hne : p ≠ [] := List.length_pos_iff.mp hp.length_pos
  have hp_last : p.dropLast ++ [b] = p := by
    rw [← hp.getLast_eq hne]
    exact List.dropLast_append_getLast hne
  have hlen : p.length = p.dropLast.length + 1 := by
    conv_lhs => rw [← hp_last]
    simp
  have hdrop_div : ((p.dropLast).map fun i => posProb i / 3).prod =
      ((p.dropLast).map posProb).prod / 3 ^ p.dropLast.length := by
    induction p.dropLast with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
      rw [ih]
      ring
  rw [hdrop_div, hlen]
  have h12 : harmonic 1 = 20 := by norm_num [harmonic]
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hp.1
  have hharm : harmonic b ≠ 0 := by
    simp only [harmonic]
    positivity
  have h1_neq : harmonic 1 ≠ 0 := by rw [h12]; norm_num
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  field_simp [h12, hharm, h1_neq, h3]
  ring

private noncomputable def c0 (b : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (harmonic 1 * posProb b / (3 * harmonic b))

private lemma valid_product_eq_c0_pathProb (b : ℕ) {p : List ℕ} (hp : ValidStatePath b p) :
    (∏ i : Fin p.length, 3⁻¹ * ENNReal.ofReal (posProb (decodeZ p (Fin.castSucc i)).toNat)) =
      c0 b * ENNReal.ofReal (pathProb 0 p) := by
  have h3 : (3⁻¹ : ℝ≥0∞) = ENNReal.ofReal (3⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hreal : (∏ i : Fin p.length,
      (posProb (decodeZ p (Fin.castSucc i)).toNat : ℝ) / 3) =
      (harmonic 1 * posProb b / (3 * harmonic b)) * pathProb 0 p := real_prod_ratio b hp
  have hfactor : ∀ i : Fin p.length,
      3⁻¹ * ENNReal.ofReal (posProb (decodeZ p (Fin.castSucc i)).toNat : ℝ) =
      ENNReal.ofReal ((posProb (decodeZ p (Fin.castSucc i)).toNat : ℝ) / 3) := by
    intro i
    rw [h3, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3⁻¹)]
    congr 1
    ring
  simp_rw [hfactor]
  rw [← ENNReal.ofReal_prod_of_nonneg
    (fun i _ => div_nonneg (by simp [posProb]; positivity) (by norm_num))]
  rw [hreal]
  rw [c0]
  have hcoef : 0 ≤ harmonic 1 * posProb b / (3 * harmonic b) := by
    apply div_nonneg
    · have h1 : (0 : ℝ) ≤ harmonic 1 := by norm_num [harmonic]
      have h2 : 0 ≤ posProb b := by simp [posProb]; positivity
      exact mul_nonneg h1 h2
    · have hbpos : 0 < (b : ℝ) := by exact_mod_cast hp.1
      have : 0 < harmonic b := by simp only [harmonic]; positivity
      positivity
  rw [ENNReal.ofReal_mul hcoef]

private lemma avoidSum_eq_dec (b : ℕ) (hb : 1 ≤ b)
    (F : List (IncrementTree × ℕ) → ℝ≥0∞) :
    avoidSum b F =
      c0 b * ∑' q : List (IncrementTree × ℕ),
        if IsDecVisit b 0 q then decWeight 0 q * F q else 0 := by
  have hvalid := avoidSum_eq_sum_valid b hb F
  have hdec := tsum_decWeight_eq 0 b F
  have hdec' : (∑' q : List (IncrementTree × ℕ),
      if IsDecVisit b 0 q then decWeight 0 q * F q else 0) =
      ∑' p : List ℕ, if IsFirstVisit b 0 p then ENNReal.ofReal (pathProb 0 p) *
        ∑' T : Fin p.length → IncrementTree,
          (∏ i, (T i).weight) * F (decList p T) else 0 := by
    simpa [decList] using hdec
  rw [hvalid, hdec']
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  by_cases hv : ValidStatePath b p
  · have hfv : IsFirstVisit b 0 p := hv.2.1
    rw [ite_eq_left hv, ite_eq_left hfv, valid_product_eq_c0_pathProb b hv]
    ring
  · have hpv : ¬ IsFirstVisit b 0 p ∨ pathProb 0 p = 0 := by
      by_cases hfv : IsFirstVisit b 0 p
      · right
        by_contra hne
        exact hv (validStatePath_of_pathProb_ne_zero (by omega : 0 < b) hfv hne)
      · left; exact hfv
    rw [ite_eq_right hv]
    rcases hpv with hfv | hzero
    · rw [ite_eq_right hfv]
      simp
    · by_cases hfv : IsFirstVisit b 0 p
      · rw [ite_eq_left hfv, hzero]
        simp
      · rw [ite_eq_right hfv]
        simp

private lemma upTo_ascent_append {b x : ℕ} {l₁ l₂ : List SpineStep} {R : IncrementTree}
    (hb : 1 ≤ b) (hsum : (x : ℤ) + (l₁.map fun a => (a.incr : ℤ)).sum = (b : ℤ))
    (h₂ : IsAvoidingFirstHit (b : ℤ) l₂) :
    upTo b (ascent (l₁ ++ l₂) (x : ℤ) R) = ascent l₂ (b : ℤ) R := by
  rw [ascent_append, hsum]
  have hlast := map_snd_ascent_avoiding b l₂ R hb h₂
  exact upTo_append_of_ends_b b (ascent l₂ (b : ℤ) R)
    (ascent l₁ (x : ℤ) (headAfter l₂ R)) hlast.1 hlast.2

private noncomputable def splitToHit (b x : ℕ) (_hb : 1 ≤ b) (_hbx : b ≤ x)
    (s : Σ _ : {l₁ : List SpineStep // PosPath b x l₁},
      {q : List SpineStep × IncrementTree // IsAvoidingFirstHit (b : ℤ) q.1}) :
    {q : List SpineStep × IncrementTree // IsFirstHit q.1 (x : ℤ)} := by
  rcases s with ⟨⟨l₁, hp₁, hs₁⟩, ⟨⟨l₂, R⟩, h₂⟩⟩
  exact ⟨(l₁ ++ l₂, R), IsPosPrefix.isFirstHit_append_avoiding hp₁ hs₁ h₂⟩

private lemma splitToHit_injective (b x : ℕ) (hb : 1 ≤ b) (hbx : b ≤ x) :
    Function.Injective (splitToHit b x hb hbx) := by
  intro s t hst
  rcases s with ⟨⟨l₁, hp₁, hs₁⟩, ⟨⟨l₂, R⟩, h₂⟩⟩
  rcases t with ⟨⟨l₁', hp₁', hs₁'⟩, ⟨⟨l₂', R'⟩, h₂'⟩⟩
  have hpair : (l₁ ++ l₂, R) = (l₁' ++ l₂', R') :=
    congrArg Subtype.val hst
  have hl : l₁ ++ l₂ = l₁' ++ l₂' := congrArg Prod.fst hpair
  have hR : R = R' := congrArg Prod.snd hpair
  have huniq := split_unique (b := (b : ℤ)) (x := (x : ℤ))
    (by exact_mod_cast hb : (0 : ℤ) < (b : ℤ))
    (l := l₁ ++ l₂) (l₁ := l₁) (l₂ := l₂) (l₁' := l₁') (l₂' := l₂')
    rfl hs₁ h₂ hl hs₁' h₂'
  rcases huniq with ⟨rfl, rfl⟩
  subst hR
  rfl

private lemma splitToHit_surjective (b x : ℕ) (hb : 1 ≤ b) (hbx : b ≤ x) :
    Function.Surjective (splitToHit b x hb hbx) := by
  intro u
  have hb0 : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hx : (b : ℤ) ≤ (x : ℤ) := by exact_mod_cast hbx
  have hvisit := u.2.exists_labelAt_eq hb0 hx
  obtain ⟨l₁, l₂, hl, hp₁, hs₁, h₂⟩ :=
    exists_split_of_visits (b := (b : ℤ)) hb0 u.1.1 (x : ℤ) u.2 hvisit
  refine ⟨⟨⟨l₁, ⟨hp₁, hs₁⟩⟩, ⟨⟨l₂, u.1.2⟩, h₂⟩⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hl.symm
  · rfl

private lemma hitSum_eq_prefix_mul_avoidSum (b x : ℕ) (hb : 1 ≤ b) (hbx : b ≤ x)
    (F : List (IncrementTree × ℕ) → ℝ≥0∞) :
    (∑' q : List SpineStep × IncrementTree,
      if IsFirstHit q.1 (x : ℤ) then
        lineW q.1 * q.2.weight * F (upTo b (ascent q.1 (x : ℤ) q.2)) else 0) =
      (∑' l₁ : {l₁ : List SpineStep // PosPath b x l₁}, lineW l₁.1) * avoidSum b F := by
  let S : Set (List SpineStep × IncrementTree) := {q | IsFirstHit q.1 (x : ℤ)}
  let fs : List SpineStep × IncrementTree → ℝ≥0∞ := fun q =>
    lineW q.1 * q.2.weight * F (upTo b (ascent q.1 (x : ℤ) q.2))
  have hH : (∑' q : List SpineStep × IncrementTree,
      if IsFirstHit q.1 (x : ℤ) then
        lineW q.1 * q.2.weight * F (upTo b (ascent q.1 (x : ℤ) q.2)) else 0) =
      ∑' q : S, fs q := by
    have hshow : (∑' q : List SpineStep × IncrementTree,
        if IsFirstHit q.1 (x : ℤ) then
          lineW q.1 * q.2.weight * F (upTo b (ascent q.1 (x : ℤ) q.2)) else 0) =
        ∑' q : List SpineStep × IncrementTree, S.indicator fs q := by
      apply tsum_congr
      intro q
      by_cases h : IsFirstHit q.1 (x : ℤ) <;> simp [Set.indicator, S, fs, h]
    rw [hshow, tsum_subtype S fs]
  rw [hH]
  let Source := {q : List SpineStep × IncrementTree // IsFirstHit q.1 (x : ℤ)}
  have hSource : (∑' q : S, fs q) = ∑' q : Source, fs q.1 := by
    apply tsum_congr; intro q; rfl
  rw [hSource]
  let Target := Σ l₁ : {l₁ : List SpineStep // PosPath b x l₁},
    {q : List SpineStep × IncrementTree // IsAvoidingFirstHit (b : ℤ) q.1}
  have hsupp : Function.support (fun q : Source => fs q.1) ⊆ Set.range (splitToHit b x hb hbx) := by
    intro q _
    obtain ⟨s, hs⟩ := splitToHit_surjective b x hb hbx q
    exact ⟨s, hs⟩
  have hinj := Function.Injective.tsum_eq (g := splitToHit b x hb hbx)
    (f := fun q : Source => fs q.1)
    (splitToHit_injective b x hb hbx) hsupp
  rw [← hinj]
  -- Now sum over Target
  rw [ENNReal.tsum_sigma']
  have hval (l₁ : {l₁ : List SpineStep // PosPath b x l₁})
      (q₂ : {q : List SpineStep × IncrementTree // IsAvoidingFirstHit (b : ℤ) q.1}) :
      fs (splitToHit b x hb hbx ⟨l₁, q₂⟩).1 =
        lineW l₁.1 * (lineW q₂.1.1 * q₂.1.2.weight *
          F (ascent q₂.1.1 (b : ℤ) q₂.1.2)) := by
    rcases l₁ with ⟨l₁, hp₁, hs₁⟩
    rcases q₂ with ⟨⟨l₂, R⟩, h₂⟩
    simp only [splitToHit, fs]
    rw [lineW_append, upTo_ascent_append hb hs₁ h₂]
    ring
  simp_rw [hval]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  congr 1
  have havoid : (∑' q : {q : List SpineStep × IncrementTree // IsAvoidingFirstHit (b : ℤ) q.1},
      lineW q.1.1 * q.1.2.weight * F (ascent q.1.1 (b : ℤ) q.1.2)) = avoidSum b F := by
    let S2 : Set (List SpineStep × IncrementTree) := {q | IsAvoidingFirstHit (b : ℤ) q.1}
    let g2 : List SpineStep × IncrementTree → ℝ≥0∞ := fun q =>
      lineW q.1 * q.2.weight * F (ascent q.1 (b : ℤ) q.2)
    have h1 : avoidSum b F = ∑' q : S2, g2 q := by
      rw [avoidSum, tsum_subtype S2 g2]
      apply tsum_congr
      intro q
      by_cases h : IsAvoidingFirstHit (b : ℤ) q.1 <;> simp [Set.indicator, S2, g2, h]
    rw [h1]
    apply tsum_congr; intro q; rfl
  exact havoid

private noncomputable def hitSum (b x : ℕ) (F : List (IncrementTree × ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' q : List SpineStep × IncrementTree,
    if IsFirstHit q.1 (x : ℤ) then
      lineW q.1 * q.2.weight * F (upTo b (ascent q.1 (x : ℤ) q.2)) else 0

private noncomputable def prefixSum (b x : ℕ) : ℝ≥0∞ :=
  ∑' l₁ : {l₁ : List SpineStep // PosPath b x l₁}, lineW l₁.1

private lemma hitSum_one (b x : ℕ) :
    hitSum b x (fun _ => 1) =
      ENNReal.ofReal (2 / ((x + 1 : ℝ) * (x + 2))) := by
  have h := tsum_not_allPos_eq x (fun _ => 1)
  rw [hitSum]
  calc
    (∑' q : List SpineStep × IncrementTree,
        if IsFirstHit q.1 (x : ℤ) then lineW q.1 * q.2.weight * 1 else 0)
        = ∑' T : IncrementTree, (if T.AllPos (x : ℤ) then 0 else T.weight) := by
          simpa only [lineW_eq_map, mul_one] using h.symm
    _ = ENNReal.ofReal (2 / ((x + 1 : ℝ) * (x + 2))) :=
          IncrementTree.tsum_weight_not_allPos x

private lemma avoidSum_one (b : ℕ) (hb : 1 ≤ b) : avoidSum b (fun _ => 1) = c0 b := by
  rw [avoidSum_eq_dec b hb (fun _ => 1)]
  have hD : (∑' q : List (IncrementTree × ℕ),
      if IsDecVisit b 0 q then decWeight 0 q * 1 else 0) = 1 := by
    simpa using tsum_isDecVisit 0 b (by omega : 0 ≤ b)
  rw [hD, mul_one]

private lemma prefix_mul_c0 (b x : ℕ) (hb : 1 ≤ b) (hbx : b ≤ x) :
    prefixSum b x * c0 b = ENNReal.ofReal (2 / ((x + 1 : ℝ) * (x + 2))) := by
  have h1 : hitSum b x (fun _ => 1) = prefixSum b x * avoidSum b (fun _ => 1) := by
    rw [hitSum, prefixSum]
    exact hitSum_eq_prefix_mul_avoidSum b x hb hbx (fun _ => 1)
  have h2 := hitSum_one b x
  have h3 := avoidSum_one b hb
  rw [h1, h3] at h2
  exact h2

open scoped Classical in
/-- **Law of the line of the first zero.** For a tree with root label `x` that has a label `0`, the
ancestral line of the first zero of the contour, read from this zero up to its first vertex of label
`b`, with the trees after the line at the vertices met before that one, has the law of the decorated
chain from `0` to its first visit of `b`. This law does not depend on `x ≥ b`. -/
theorem tsum_isFirstHit_upTo_ascent (x b : ℕ) (hb : 1 ≤ b) (hbx : b ≤ x)
    (F : List (IncrementTree × ℕ) → ℝ≥0∞) :
    ∑' q : List SpineStep × IncrementTree, (if IsFirstHit q.1 x then
        (q.1.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod * q.2.weight *
          F (upTo b (ascent q.1 x q.2)) else 0) =
      ENNReal.ofReal (2 / ((x + 1) * (x + 2))) *
        ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit b 0 q then decWeight 0 q * F q else 0 := by
  let D : ℝ≥0∞ := ∑' q : List (IncrementTree × ℕ),
    if IsDecVisit b 0 q then decWeight 0 q * F q else 0
  have h1 : (∑' q : List SpineStep × IncrementTree,
      if IsFirstHit q.1 x then
        (q.1.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod * q.2.weight *
          F (upTo b (ascent q.1 x q.2)) else 0) = hitSum b x F := by
    rw [hitSum]
    apply tsum_congr
    intro q
    by_cases h : IsFirstHit q.1 (x : ℤ) <;> simp [lineW_eq_map, h]
  have h2 : hitSum b x F = prefixSum b x * avoidSum b F := by
    rw [hitSum, prefixSum]
    exact hitSum_eq_prefix_mul_avoidSum b x hb hbx F
  have h3 : avoidSum b F = c0 b * D := by
    rw [avoidSum_eq_dec b hb F]
  have h4 : prefixSum b x * c0 b = ENNReal.ofReal (2 / ((x + 1) * (x + 2))) :=
    prefix_mul_c0 b x hb hbx
  calc
    (∑' q : List SpineStep × IncrementTree, (if IsFirstHit q.1 x then
        (q.1.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod * q.2.weight *
          F (upTo b (ascent q.1 x q.2)) else 0))
        = hitSum b x F := h1
    _ = prefixSum b x * avoidSum b F := h2
    _ = prefixSum b x * (c0 b * D) := by rw [h3]
    _ = (prefixSum b x * c0 b) * D := by rw [mul_assoc]
    _ = ENNReal.ofReal (2 / ((x + 1) * (x + 2))) * D := by rw [h4]

end IncrementTree

end BrownianMap

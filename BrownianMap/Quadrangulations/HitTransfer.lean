/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FreeTree
public import BrownianMap.Quadrangulations.FreeTreeEstimates
public import BrownianMap.Quadrangulations.FirstHit
public import BrownianMap.Quadrangulations.SpineChain
public import BrownianMap.Quadrangulations.DecoratedChain
public import BrownianMap.Quadrangulations.FirstHitLaw
public import BrownianMap.Quadrangulations.PrefixTransfer
public import BrownianMap.Quadrangulations.ForestSize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transfer from decorated paths to trees with a fixed number of edges

`exists_tsum_lt_exploreTime_le` bounds the tail of the exploration time `exploreTime` of a decorated
path up to its first visit of `b`. `tsum_isFirstHit_numNodes_eq_le` transfers an event on the line
of the first zero, decided by time `N`, from decorated paths to trees with `n` edges, and
`exists_tsum_isFirstHit_lt_exploreTime_le` bounds the mass of the trees with `n` edges for which
this exploration takes a long time.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap

namespace IncrementTree

open SpineChain

/-- The time from the zero to explore the trees of a decorated path and reach its last vertex. -/
def exploreTime (q : List (IncrementTree × ℕ)) : ℕ :=
  (q.map fun u => 2 * u.1.numNodes + 1).sum

private lemma exploreTime_eq (q : List (IncrementTree × ℕ)) :
    exploreTime q = 2 * (q.map fun u => u.1.numNodes).sum + q.length := by
  induction q with
  | nil => simp [exploreTime]
  | cons u q ih => simp [exploreTime] at ih ⊢; omega

private lemma exploreTime_ofFn {p : List ℕ} (T : Fin p.length → IncrementTree) :
    exploreTime (List.ofFn fun i => (T i, p.get i)) = 2 * forestSize T + p.length := by
  simp [exploreTime_eq, forestSize, List.sum_ofFn]

/-- The exploration time before the first visit of `b` has tail at most of order
`b ^ 2 / √t`. -/
theorem exists_tsum_lt_exploreTime_le : ∃ C : ℝ, 0 < C ∧ ∀ b t : ℕ, 1 ≤ t →
    ∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b 0 q ∧ t < exploreTime q then decWeight 0 q else 0) ≤
        ENNReal.ofReal (C * b ^ 2 / √t) := by
  classical
  obtain ⟨C, hC, hforest⟩ := exists_tsum_forest_corners_le
  refine ⟨C * (3 / 2), mul_pos hC (by norm_num), ?_⟩
  intro b t ht
  have hrewrite :
      (fun q : List (IncrementTree × ℕ) =>
        if IsDecVisit b 0 q ∧ t < exploreTime q then decWeight 0 q else 0) =
      (fun q => if IsDecVisit b 0 q then
        decWeight 0 q * (if t < exploreTime q then 1 else 0) else 0) := by
    funext q
    by_cases hq : IsDecVisit b 0 q <;> by_cases htime : t < exploreTime q <;>
      simp [hq, htime]
  rw [hrewrite, tsum_decWeight_eq]
  let K : ℝ≥0∞ := ENNReal.ofReal (C / √t)
  have hK (k : ℕ) : ENNReal.ofReal (C * k / √t) = K * k := by
    calc
      ENNReal.ofReal (C * k / √t) = ENNReal.ofReal ((C / √t) * k) := by
        congr 1
        ring
      _ = ENNReal.ofReal (C / √t) * ENNReal.ofReal (k : ℝ) :=
        ENNReal.ofReal_mul (div_nonneg hC.le (Real.sqrt_nonneg _))
      _ = K * k := by simp [K]
  have hinner (p : List ℕ) :
      (∑' T : Fin p.length → IncrementTree,
        (∏ i, (T i).weight) *
          (if t < exploreTime (List.ofFn fun i => (T i, p.get i)) then 1 else 0)) ≤
        K * p.length := by
    have heq :
        (∑' T : Fin p.length → IncrementTree,
          (∏ i, (T i).weight) *
            (if t < exploreTime (List.ofFn fun i => (T i, p.get i)) then 1 else 0)) =
        ∑' T : Fin p.length → IncrementTree,
          (if t < 2 * forestSize T + p.length then ∏ i, (T i).weight else 0) := by
      apply tsum_congr
      intro T
      simp only [exploreTime_ofFn]
      by_cases htime : t < 2 * forestSize T + p.length <;> simp [htime]
    rw [heq, ← hK p.length]
    exact hforest p.length t ht
  calc
    (∑' p : List ℕ, if IsFirstVisit b 0 p then ENNReal.ofReal (pathProb 0 p) *
        ∑' T : Fin p.length → IncrementTree, (∏ i, (T i).weight) *
          (if t < exploreTime (List.ofFn fun i => (T i, p.get i)) then 1 else 0) else 0) ≤
        ∑' p : List ℕ, if IsFirstVisit b 0 p then
          ENNReal.ofReal (pathProb 0 p) * (K * p.length) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases hp : IsFirstVisit b 0 p
      · simp only [hp, ite_true]
        gcongr
        exact hinner p
      · simp [hp]
    _ = K * ∑' p : List ℕ, if IsFirstVisit b 0 p then
        ENNReal.ofReal (pathProb 0 p) * (p.length : ℝ≥0∞) else 0 := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro p
      split_ifs <;> ring
    _ ≤ K * ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (0 : ℝ) ^ 2)) := by
      gcongr
      simpa only [Nat.cast_zero] using
        tsum_isFirstVisit_length_le 0 b (Nat.zero_le b)
    _ = ENNReal.ofReal (C * (3 / 2) * b ^ 2 / √t) := by
      have htR : (0 : ℝ) < t := by exact_mod_cast (Nat.zero_lt_of_lt ht)
      have hsqrt : (0 : ℝ) < √t := Real.sqrt_pos.2 htR
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      rw [show C * (3 / 2) * (b : ℝ) ^ 2 / √t =
        (C / √t) * (3 / 2 * (b : ℝ) ^ 2) by ring]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C / √t)]

open scoped Classical in
private lemma tsum_firstHit_eq (x : ℕ)
    (W : List SpineStep × IncrementTree → ℝ≥0∞) (V : IncrementTree → ℝ≥0∞)
    (h : ∀ u, IsFirstHit u.1 x → W u = V (assemble u.1 u.2)) :
    (∑' u : List SpineStep × IncrementTree,
      if IsFirstHit u.1 x then W u else 0) =
      ∑' T : IncrementTree, if ¬T.AllPos x then V T else 0 := by
  let D : Set (List SpineStep × IncrementTree) := {u | IsFirstHit u.1 x}
  let A : Set IncrementTree := {T | ¬T.AllPos x}
  have hD := tsum_subtype D W
  have hA := tsum_subtype A V
  simp only [D, A, Set.indicator, Set.mem_ofPred_eq] at hD hA
  calc
    (∑' u : List SpineStep × IncrementTree,
      if IsFirstHit u.1 x then W u else 0) = ∑' u : D, W u := hD.symm
    _ = ∑' u : D, V (assemble u.1.1 u.1.2) := by
      apply tsum_congr
      intro u
      exact h u u.property
    _ = ∑' T : A, V T := by
      let e : D ≃ A := Set.BijOn.equiv (fun u : List SpineStep × IncrementTree =>
        assemble u.1 u.2) (bijOn_assemble x)
      exact Equiv.tsum_eq e (fun T : A => V T)
    _ = ∑' T : IncrementTree, if ¬T.AllPos x then V T else 0 := by
      convert hA using 1
      apply tsum_congr
      intro T
      by_cases hT : ¬T.AllPos x <;> simp [hT]

private lemma upTo_append_of_mem (b : ℕ) (q r : List (IncrementTree × ℕ))
    (hq : b ∈ q.map Prod.snd) : upTo b (q ++ r) = upTo b q := by
  induction q with
  | nil => simp at hq
  | cons u q ih =>
    by_cases hu : u.2 = b
    · simp [upTo, hu]
    · simp only [List.map_cons, List.mem_cons] at hq
      simp [upTo, hu, ih (hq.resolve_left (Ne.symm hu))]

private lemma upTo_append_of_not_mem (b : ℕ) (q r : List (IncrementTree × ℕ))
    (hq : b ∉ q.map Prod.snd) : upTo b (q ++ r) = upTo b q ++ upTo b r := by
  induction q with
  | nil => rfl
  | cons u q ih =>
    have hu : u.2 ≠ b := by
      intro hu
      apply hq
      simp [hu]
    simp only [List.map_cons, List.mem_cons] at hq
    simp [upTo, hu, ih (fun hmem => hq (Or.inr hmem))]

private lemma upTo_eq_self_of_not_mem (b : ℕ) (q : List (IncrementTree × ℕ))
    (hq : b ∉ q.map Prod.snd) : upTo b q = q := by
  induction q with
  | nil => rfl
  | cons u q ih =>
    have hu : u.2 ≠ b := by
      intro hu
      apply hq
      simp [hu]
    simp only [List.map_cons, List.mem_cons] at hq
    simp [upTo, hu, ih (fun hmem => hq (Or.inr hmem))]

private lemma mem_ascent_of_firstHit {l : List SpineStep} {x : ℤ} {R : IncrementTree}
    {b : ℕ} (hb : 1 ≤ b) (hbx : b ≤ x.toNat) (h : IsFirstHit l x) :
    b ∈ (ascent l x R).map Prod.snd := by
  induction l generalizing x R with
  | nil =>
    simp only [IsFirstHit] at h
    subst x
    simp at hbx
    omega
  | cons a l ih =>
    have hx := h.1
    have htail := h.2.2
    by_cases hby : b ≤ (x + (a.incr : ℤ)).toNat
    · simp only [ascent, List.map_append, List.mem_append]
      exact Or.inl (ih hby htail)
    · have hxb : x.toNat = b := by
        have hxt : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
        have hy0 : 0 ≤ x + (a.incr : ℤ) := by
          cases a.incr <;> simp <;> omega
        have hyt : ((x + (a.incr : ℤ)).toNat : ℤ) = x + (a.incr : ℤ) :=
          Int.toNat_of_nonneg hy0
        have hbxZ : (b : ℤ) ≤ x := by
          rw [← hxt]
          exact_mod_cast hbx
        have hbyZ : x + (a.incr : ℤ) < (b : ℤ) := by
          rw [← hyt]
          exact_mod_cast (Nat.lt_of_not_ge hby)
        rcases SignType.trichotomy a.incr with hε | hε | hε <;>
          simp [hε] at hyt hxt hbxZ hbyZ ⊢ <;> omega
      simp [ascent, hxb]

private lemma exists_return_decomposition {l : List SpineStep} {x : ℤ} {R : IncrementTree}
    {b : ℕ} (hmem : b ∈ (ascent l x R).map Prod.snd) :
    ∃ l₁ a l', l = l₁ ++ a :: l' ∧
      (x + (l₁.map fun s => (s.incr : ℤ)).sum).toNat = b ∧
      upTo b (ascent l x R) =
        ascent (a :: l') (x + (l₁.map fun s => (s.incr : ℤ)).sum) R := by
  induction l generalizing x R with
  | nil =>
    simp only [ascent, List.map_nil] at hmem
    cases hmem
  | cons a l ih =>
    simp only [ascent, List.map_append, List.mem_append] at hmem
    by_cases htail : b ∈ (ascent l (x + a.incr) R).map Prod.snd
    · obtain ⟨l₁, a₀, l', hl, hx, hq⟩ := ih htail
      refine ⟨a :: l₁, a₀, l', by simp [hl], ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        rw [← add_assoc, hx]
      · change upTo b (ascent l (x + a.incr) R ++ [(headAfter l R, x.toNat)]) = _
        rw [upTo_append_of_mem b _ _ htail, hq]
        rw [show x + (a.incr : ℤ) + (l₁.map fun s => (s.incr : ℤ)).sum =
          x + ((a :: l₁).map fun s => (s.incr : ℤ)).sum by simp [add_assoc]]
    · have hx : x.toNat = b := by
        have hx' : b = x.toNat := by simpa using hmem.resolve_left htail
        exact hx'.symm
      refine ⟨[], a, l, by simp, by simp [hx], ?_⟩
      change upTo b (ascent l (x + a.incr) R ++ [(headAfter l R, x.toNat)]) = _
      rw [upTo_append_of_not_mem b _ _ htail]
      rw [upTo_eq_self_of_not_mem b _ htail]
      have hs : upTo b [(headAfter l R, x.toNat)] = [(headAfter l R, x.toNat)] := by
        simp [upTo, hx]
      rw [hs]
      simp only [List.map_nil, List.sum_nil, add_zero, ascent]

private lemma headAfter_append (l₁ l₂ : List SpineStep) (R : IncrementTree) :
    headAfter (l₁ ++ l₂) R = headAfter l₁ (headAfter l₂ R) := by
  cases l₁ <;> rfl

private lemma ascent_append (l₁ l₂ : List SpineStep) (x : ℤ) (R : IncrementTree) :
    ascent (l₁ ++ l₂) x R =
      ascent l₂ (x + (l₁.map fun a => (a.incr : ℤ)).sum) R ++
        ascent l₁ x (headAfter l₂ R) := by
  induction l₁ generalizing x with
  | nil => simp [ascent]
  | cons a l₁ ih =>
    simp only [List.cons_append, ascent, List.map_cons, List.sum_cons, ih,
      headAfter_append]
    rw [List.append_assoc]
    congr 2
    simp only [add_assoc]

private lemma isFirstHit_of_map_eq {l l' : List SpineStep} {x : ℤ}
    (h : l.map (fun a => (a.before, a.incr)) = l'.map (fun a => (a.before, a.incr)))
    (hl : IsFirstHit l x) : IsFirstHit l' x := by
  induction l generalizing l' x with
  | nil =>
    cases l' <;> simp_all [IsFirstHit]
  | cons a l ih =>
    cases l' with
    | nil => simp at h
    | cons a' l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hb : a.before = a'.before := congrArg Prod.fst h.1
      have hi : a.incr = a'.incr := congrArg Prod.snd h.1
      simp only [IsFirstHit] at hl ⊢
      refine ⟨hl.1, ?_, ?_⟩
      · rw [← hb]
        exact hl.2.1
      · rw [← hi]
        exact ih h.2 hl.2.2

private lemma exploredLabels_eq_of_map_eq {l l' : List SpineStep} {x : ℤ}
    (h : l.map (fun a => (a.before, a.incr)) = l'.map (fun a => (a.before, a.incr))) :
    exploredLabels l x = exploredLabels l' x := by
  induction l generalizing l' x with
  | nil => cases l' <;> simp_all [exploredLabels]
  | cons a l ih =>
    cases l' with
    | nil => simp at h
    | cons a' l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hb : a.before = a'.before := congrArg Prod.fst h.1
      have hi : a.incr = a'.incr := congrArg Prod.snd h.1
      simp only [exploredLabels, ← hb, ← hi]
      rw [ih h.2]

private lemma numNodes_assemble (l : List SpineStep) (R : IncrementTree) :
    (assemble l R).numNodes =
      (l.map fun a => a.before.numNodes + a.after.numNodes + 1).sum + R.numNodes := by
  induction l with
  | nil => simp [assemble]
  | cons a l ih =>
    simp only [assemble, numNodes_join, BinaryTree.numNodes, ih, List.map_cons,
      List.sum_cons]
    omega

private lemma length_exploredLabels (l : List SpineStep) (x : ℤ) :
    (exploredLabels l x).length = (l.map fun a => 2 * a.before.numNodes + 1).sum := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [exploredLabels, List.length_append, length_contourLabels, ih,
      List.map_cons, List.sum_cons]

private lemma exploreTime_append (q r : List (IncrementTree × ℕ)) :
    exploreTime (q ++ r) = exploreTime q + exploreTime r := by
  simp [exploreTime, List.sum_append]

private lemma exploreTime_ascent_cons (a : SpineStep) (l : List SpineStep)
    (x : ℤ) (R : IncrementTree) :
    exploreTime (ascent (a :: l) x R) =
      2 * R.numNodes + 1 + (l.map fun s => 2 * s.after.numNodes + 1).sum := by
  induction l generalizing a x with
  | nil => simp [ascent, exploreTime, headAfter]
  | cons b l ih =>
    change exploreTime (ascent (b :: l) (x + a.incr) R ++ [(b.after, x.toNat)]) = _
    rw [exploreTime_append, ih]
    simp only [exploreTime, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private lemma join_assoc' (P Q A : IncrementTree) :
    (P.join Q).join A = P.join (Q.join A) := by
  induction P with
  | nil => rfl
  | node ε t s _ ihs => simp only [join]; rw [ihs]

private lemma assemble_append (l₁ : List SpineStep) (a : SpineStep)
    (l' : List SpineStep) (R : IncrementTree) :
    assemble (l₁ ++ a :: l') R =
      assemble l₁ (a.before.join (.node a.incr (assemble l' R) a.after)) := by
  induction l₁ with
  | nil => rfl
  | cons b l₁ ih => simp only [List.cons_append, assemble, ih]

/-- The corner at which the contour returns to the selected vertex of the ancestral line. -/
private def returnCorner (l₁ : List SpineStep) (a : SpineStep)
    (l' : List SpineStep) (R : IncrementTree) : Corner where
  line := l₁
  before := a.before.join (.node a.incr (assemble l' R) .nil)
  after := a.after

private lemma returnCorner_tree (l₁ : List SpineStep) (a : SpineStep)
    (l' : List SpineStep) (R : IncrementTree) :
    (returnCorner l₁ a l' R).tree = assemble (l₁ ++ a :: l') R := by
  simp only [Corner.tree, returnCorner, join_assoc', join, assemble_append]

private lemma before_after_sum (l : List SpineStep) :
    2 * (l.map fun a => a.before.numNodes + a.after.numNodes + 1).sum =
      (l.map fun a => 2 * a.before.numNodes + 1).sum +
        (l.map fun a => 2 * a.after.numNodes + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega

private lemma returnCorner_time (l₁ : List SpineStep) (a : SpineStep)
    (l' : List SpineStep) (R : IncrementTree) (x : ℤ) :
    (returnCorner l₁ a l' R).time =
      (exploredLabels (l₁ ++ a :: l') x).length +
        exploreTime (ascent (a :: l')
          (x + (l₁.map fun s => (s.incr : ℤ)).sum) R) := by
  have hsum := before_after_sum l'
  simp only [Corner.time, returnCorner, numNodes_join, BinaryTree.numNodes,
    add_zero, length_exploredLabels, exploreTime_ascent_cons, numNodes_assemble,
    List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

private def returnExplored (N : ℕ) (x b : ℕ)
    (S : Set (List (IncrementTree × ℕ))) :
    Set (List (IncrementTree × SignType) × IncrementTree) :=
  {p | ∃ l₁ a l' R,
    ((x : ℤ) + (l₁.map fun s => (s.incr : ℤ)).sum).toNat = b ∧
      IsFirstHit (l₁ ++ a :: l') x ∧
      upTo b (ascent (l₁ ++ a :: l') x R) =
        ascent (a :: l') ((x : ℤ) + (l₁.map fun s => (s.incr : ℤ)).sum) R ∧
      upTo b (ascent (l₁ ++ a :: l') x R) ∈ S ∧
      (returnCorner l₁ a l' R).time ≤ N ∧ p = (returnCorner l₁ a l' R).explored}

private lemma corner_time_eq_of_explored {c d : Corner}
    (h : c.explored = d.explored) : c.time = d.time := by
  have hline := congrArg Prod.fst h
  have hbefore := congrArg Prod.snd h
  change c.line.map (fun a => (a.before, a.incr)) =
    d.line.map (fun a => (a.before, a.incr)) at hline
  change c.before = d.before at hbefore
  simp only [Corner.time, hbefore]
  have hn := congrArg (List.map fun u => 2 * u.1.numNodes + 1) hline
  have hsum := congrArg List.sum hn
  exact congrArg (fun k => k + 2 * d.before.numNodes)
    (by simpa only [List.map_map, Function.comp_def] using hsum)

private lemma exists_data_of_returnExplored {N : ℕ} {x b : ℕ}
    {S : Set (List (IncrementTree × ℕ))} {c : Corner}
    (hc : c.explored ∈ returnExplored N x b S) :
    ∃ u : List SpineStep × IncrementTree,
      IsFirstHit u.1 x ∧ c.tree = assemble u.1 u.2 ∧
      upTo b (ascent u.1 x u.2) ∈ S ∧
      c.time = (exploredLabels u.1 x).length +
        exploreTime (upTo b (ascent u.1 x u.2)) ∧ c.time ≤ N := by
  rcases hc with ⟨l₁, a, l', R, hlabel, hfirst, hq, hqS, htime, hexpl⟩
  have hline := congrArg Prod.fst hexpl
  have hbefore := congrArg Prod.snd hexpl
  change c.line.map (fun s => (s.before, s.incr)) =
    l₁.map (fun s => (s.before, s.incr)) at hline
  change c.before = a.before.join (.node a.incr (assemble l' R) .nil) at hbefore
  let a' : SpineStep := { before := a.before, incr := a.incr, after := c.after }
  let u : List SpineStep × IncrementTree := (c.line ++ a' :: l', R)
  have hmap : (l₁ ++ a :: l').map (fun s => (s.before, s.incr)) =
      (c.line ++ a' :: l').map (fun s => (s.before, s.incr)) := by
    simp only [List.map_append, List.map_cons, hline]
    rfl
  have hmem : b ∈ (ascent (a :: l')
      ((x : ℤ) + (l₁.map fun s => (s.incr : ℤ)).sum) R).map Prod.snd := by
    apply List.mem_map.2
    refine ⟨(headAfter l' R,
      ((x : ℤ) + (l₁.map fun s => (s.incr : ℤ)).sum).toNat), ?_, hlabel⟩
    simp [ascent]
  have hpre : upTo b (ascent (l₁ ++ a :: l') x R) =
      upTo b (ascent (a :: l') ((x : ℤ) +
        (l₁.map fun s => (s.incr : ℤ)).sum) R) := by
    rw [ascent_append, upTo_append_of_mem b _ _ hmem]
  have hself : upTo b (ascent (a :: l') ((x : ℤ) +
      (l₁.map fun s => (s.incr : ℤ)).sum) R) =
      ascent (a :: l') ((x : ℤ) + (l₁.map fun s => (s.incr : ℤ)).sum) R := by
    rw [← hpre]
    exact hq
  have hincr : c.line.map (fun s => (s.incr : ℤ)) =
      l₁.map (fun s => (s.incr : ℤ)) := by
    have hi := congrArg (List.map fun u => (u.2 : ℤ)) hline
    simpa only [List.map_map, Function.comp_def] using hi
  have hmem' : b ∈ (ascent (a' :: l')
      ((x : ℤ) + (c.line.map fun s => (s.incr : ℤ)).sum) R).map Prod.snd := by
    simpa only [a', hincr, ascent] using hmem
  have hself' : upTo b (ascent (a' :: l') ((x : ℤ) +
      (c.line.map fun s => (s.incr : ℤ)).sum) R) =
      ascent (a' :: l') ((x : ℤ) + (c.line.map fun s => (s.incr : ℤ)).sum) R := by
    simpa only [a', hincr, ascent] using hself
  have hqu : upTo b (ascent u.1 x u.2) =
      ascent (a :: l') ((x : ℤ) + (l₁.map fun s => (s.incr : ℤ)).sum) R := by
    simp only [u]
    rw [ascent_append, upTo_append_of_mem b _ _ hmem', hself']
    simp only [a', hincr, ascent]
  refine ⟨u, isFirstHit_of_map_eq hmap hfirst, ?_, ?_, ?_, ?_⟩
  · simp only [Corner.tree, hbefore, u, join_assoc', join]
    exact (assemble_append c.line a' l' R).symm
  · rw [hqu]
    rwa [hq] at hqS
  · have hctime : c.time = (returnCorner l₁ a l' R).time :=
      corner_time_eq_of_explored hexpl
    rw [hctime, returnCorner_time l₁ a l' R (x : ℤ), hqu]
    have hsigma := exploredLabels_eq_of_map_eq hmap (x := (x : ℤ))
    exact congrArg (fun k : ℕ => k + exploreTime (ascent (a :: l')
      ((x : ℤ) + (l₁.map fun s => (s.incr : ℤ)).sum) R)) (congrArg List.length hsigma)
  · rwa [corner_time_eq_of_explored hexpl]

open scoped Classical in
private lemma tsum_firstHit_le (x : ℕ)
    (W : List SpineStep × IncrementTree → ℝ≥0∞) (V : IncrementTree → ℝ≥0∞)
    (h : ∀ u, IsFirstHit u.1 x → V (assemble u.1 u.2) ≤ W u) :
    (∑' T : IncrementTree, if ¬T.AllPos x then V T else 0) ≤
      ∑' u : List SpineStep × IncrementTree,
        if IsFirstHit u.1 x then W u else 0 := by
  calc
    (∑' T : IncrementTree, if ¬T.AllPos x then V T else 0) =
        ∑' u : List SpineStep × IncrementTree, if IsFirstHit u.1 x then
          V (assemble u.1 u.2) else 0 := by
      symm
      exact tsum_firstHit_eq x (fun u => V (assemble u.1 u.2)) V (fun _ _ => rfl)
    _ ≤ ∑' u : List SpineStep × IncrementTree,
        if IsFirstHit u.1 x then W u else 0 := by
      apply ENNReal.tsum_le_tsum
      intro u
      by_cases hu : IsFirstHit u.1 x
      · simp only [hu, ite_true]
        exact h u hu
      · simp [hu]

open scoped Classical in
/-- **Transfer to trees with `n` edges.** The mass of the trees with `n` edges whose line from the
first zero to its first vertex of label `b` lies in `S`, the contour being back at this vertex by
time `N`, is at most `2 / (2 n + 1 - N) * 2 / ((x + 1) (x + 2))` times the weight of `S`. -/
theorem tsum_isFirstHit_numNodes_eq_le (n N x b : ℕ) (hb : 1 ≤ b) (hbx : b ≤ x)
    (hN : N ≤ 2 * n) (S : Set (List (IncrementTree × ℕ))) :
    ∑' u : List SpineStep × IncrementTree,
      (if IsFirstHit u.1 x ∧ (assemble u.1 u.2).numNodes = n ∧
          (exploredLabels u.1 x).length +
              exploreTime (upTo b (ascent u.1 x u.2)) ≤ N ∧
            upTo b (ascent u.1 x u.2) ∈ S then
        (assemble u.1 u.2).weight else 0) ≤
      ENNReal.ofReal (2 / (2 * n + 1 - N) * (2 / ((x + 1) * (x + 2)))) *
        ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit b 0 q ∧ q ∈ S then decWeight 0 q else 0 := by
  let S' := returnExplored N x b S
  let E : (List SpineStep × IncrementTree) → Prop := fun u =>
    (assemble u.1 u.2).numNodes = n ∧
      (exploredLabels u.1 x).length + exploreTime (upTo b (ascent u.1 x u.2)) ≤ N ∧
        upTo b (ascent u.1 x u.2) ∈ S
  let P : IncrementTree → Prop := fun T => T.numNodes = n ∧
    ∃ c : Corner, c.tree = T ∧ c.explored ∈ S'
  have hEP (u : List SpineStep × IncrementTree) (hu : IsFirstHit u.1 x) :
      E u ↔ P (assemble u.1 u.2) := by
    constructor
    · rintro ⟨hn, htime, hqS⟩
      have hmem := mem_ascent_of_firstHit (R := u.2) hb (by exact_mod_cast hbx) hu
      obtain ⟨l₁, a, l', hl, hlabel, hq⟩ := exists_return_decomposition hmem
      let c := returnCorner l₁ a l' u.2
      have hq' : upTo b (ascent (l₁ ++ a :: l') x u.2) =
          ascent (a :: l') ((x : ℤ) +
            (l₁.map fun s => (s.incr : ℤ)).sum) u.2 := by
        simpa only [← hl] using hq
      have hqS' : upTo b (ascent (l₁ ++ a :: l') x u.2) ∈ S := by
        simpa only [← hl] using hqS
      refine ⟨hn, c, ?_, ?_⟩
      · simp only [c, returnCorner_tree, ← hl]
      · refine ⟨l₁, a, l', u.2, hlabel, by simpa only [← hl] using hu,
          hq', hqS', ?_, rfl⟩
        calc
          c.time = (exploredLabels u.1 x).length +
              exploreTime (upTo b (ascent u.1 x u.2)) := by
            change (returnCorner l₁ a l' u.2).time = _
            rw [returnCorner_time l₁ a l' u.2 (x : ℤ), ← hq', ← hl]
          _ ≤ N := htime
    · rintro ⟨hn, c, hct, hc⟩
      obtain ⟨v, hv, hcv, hqS, hctime, hcN⟩ := exists_data_of_returnExplored hc
      have huv : v = u := (bijOn_assemble x).injOn hv hu (hcv.symm.trans hct)
      subst v
      rw [hctime] at hcN
      exact ⟨hn, hcN, hqS⟩
  have hnotPos {T : IncrementTree} (hT : ∃ c : Corner, c.tree = T ∧ c.explored ∈ S') :
      ¬T.AllPos x := by
    obtain ⟨c, hct, hc⟩ := hT
    obtain ⟨u, hu, hcu, _⟩ := exists_data_of_returnExplored hc
    rw [← hct, hcu]
    exact (bijOn_assemble x).mapsTo hu
  have hS : ∀ c : Corner, c.explored ∈ S' → c.time ≤ N := by
    intro c hc
    obtain ⟨u, hu, hcu, hqS, hctime, hcN⟩ := exists_data_of_returnExplored hc
    exact hcN
  have huniq : ∀ c c' : Corner, c.tree = c'.tree →
      c.explored ∈ S' → c'.explored ∈ S' → c = c' := by
    intro c c' htree hc hc'
    obtain ⟨u, hu, hcu, hqSu, hctime, hcN⟩ := exists_data_of_returnExplored hc
    obtain ⟨v, hv, hcv, hqSv, hctime', hcN'⟩ := exists_data_of_returnExplored hc'
    have huv : u = v := (bijOn_assemble x).injOn hu hv
      (hcu.symm.trans (htree.trans hcv))
    subst v
    have htimes : c'.time = c.time := by rw [hctime', hctime]
    obtain ⟨d, hd, hduniq⟩ := existsUnique_corner c.tree c.time c.time_le
    have hcd : c = d := hduniq c ⟨rfl, rfl⟩
    have hc'd : c' = d := hduniq c' ⟨htree.symm, htimes⟩
    exact hcd.trans hc'd.symm
  have hleft : (∑' u : List SpineStep × IncrementTree,
      if IsFirstHit u.1 x ∧ E u then (assemble u.1 u.2).weight else 0) =
      ∑' T : IncrementTree, if P T then T.weight else 0 := by
    let W : List SpineStep × IncrementTree → ℝ≥0∞ := fun u =>
      if E u then (assemble u.1 u.2).weight else 0
    let V : IncrementTree → ℝ≥0∞ := fun T => if P T then T.weight else 0
    have htransport := tsum_firstHit_eq x W V (fun u hu => by
      by_cases hEu : E u
      · have hPu := (hEP u hu).mp hEu
        simp [W, V, hEu, hPu]
      · have hPu : ¬P (assemble u.1 u.2) := fun hP => hEu ((hEP u hu).mpr hP)
        simp [W, V, hEu, hPu])
    calc
      (∑' u : List SpineStep × IncrementTree,
        if IsFirstHit u.1 x ∧ E u then (assemble u.1 u.2).weight else 0) =
          ∑' u : List SpineStep × IncrementTree,
            if IsFirstHit u.1 x then W u else 0 := by
        apply tsum_congr
        intro u
        by_cases hu : IsFirstHit u.1 x <;> by_cases hEu : E u <;>
          simp [W, hu, hEu]
      _ = ∑' T : IncrementTree, if ¬T.AllPos x then V T else 0 := htransport
      _ = ∑' T : IncrementTree, if P T then T.weight else 0 := by
        apply tsum_congr
        intro T
        by_cases hT : P T
        · have hpos := hnotPos hT.2
          simp [V, hT, hpos]
        · simp [V, hT]
  have hright : (∑' T : IncrementTree,
      if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S' then T.weight else 0) ≤
      ∑' u : List SpineStep × IncrementTree,
        if IsFirstHit u.1 x ∧ upTo b (ascent u.1 x u.2) ∈ S then
          (assemble u.1 u.2).weight else 0 := by
    let W : List SpineStep × IncrementTree → ℝ≥0∞ := fun u =>
      if upTo b (ascent u.1 x u.2) ∈ S then (assemble u.1 u.2).weight else 0
    let V : IncrementTree → ℝ≥0∞ := fun T =>
      if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S' then T.weight else 0
    have hVW (u : List SpineStep × IncrementTree) (hu : IsFirstHit u.1 x) :
        V (assemble u.1 u.2) ≤ W u := by
      by_cases hex : ∃ c : Corner, c.tree = assemble u.1 u.2 ∧ c.explored ∈ S'
      · obtain ⟨c, hct, hc⟩ := hex
        obtain ⟨v, hv, hcv, hqS, hctime, hcN⟩ := exists_data_of_returnExplored hc
        have huv : v = u := (bijOn_assemble x).injOn hv hu (hcv.symm.trans hct)
        subst v
        simp only [V, W, hqS, ite_true]
        split_ifs <;> simp
      · simp [V, W, hex]
    calc
      (∑' T : IncrementTree,
        if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S' then T.weight else 0) =
          ∑' T : IncrementTree, if ¬T.AllPos x then V T else 0 := by
        apply tsum_congr
        intro T
        by_cases hex : ∃ c : Corner, c.tree = T ∧ c.explored ∈ S'
        · have hpos := hnotPos hex
          simp [V, hex, hpos]
        · simp [V, hex]
      _ ≤ ∑' u : List SpineStep × IncrementTree,
          if IsFirstHit u.1 x then W u else 0 := tsum_firstHit_le x W V hVW
      _ = ∑' u : List SpineStep × IncrementTree,
          if IsFirstHit u.1 x ∧ upTo b (ascent u.1 x u.2) ∈ S then
            (assemble u.1 u.2).weight else 0 := by
        apply tsum_congr
        intro u
        by_cases hu : IsFirstHit u.1 x <;>
          by_cases hq : upTo b (ascent u.1 x u.2) ∈ S <;> simp [W, hu, hq]
  have hlaw := tsum_isFirstHit_upTo_ascent x b hb hbx
    (fun q => if q ∈ S then 1 else 0)
  simp only [← weight_assemble] at hlaw
  have hlaw' : (∑' u : List SpineStep × IncrementTree,
      if IsFirstHit u.1 x ∧ upTo b (ascent u.1 x u.2) ∈ S then
        (assemble u.1 u.2).weight else 0) =
      ENNReal.ofReal (2 / ((x + 1) * (x + 2))) *
        ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit b 0 q ∧ q ∈ S then decWeight 0 q else 0 := by
    calc
      (∑' u : List SpineStep × IncrementTree,
        if IsFirstHit u.1 x ∧ upTo b (ascent u.1 x u.2) ∈ S then
          (assemble u.1 u.2).weight else 0) =
          ∑' u : List SpineStep × IncrementTree, if IsFirstHit u.1 x then
            (assemble u.1 u.2).weight *
              (if upTo b (ascent u.1 x u.2) ∈ S then 1 else 0) else 0 := by
        apply tsum_congr
        intro u
        by_cases hu : IsFirstHit u.1 x <;>
          by_cases hq : upTo b (ascent u.1 x u.2) ∈ S <;> simp [hu, hq]
      _ = _ := hlaw
      _ = _ := by
        apply congrArg (ENNReal.ofReal (2 / ((x + 1) * (x + 2))) * ·)
        apply tsum_congr
        intro q
        by_cases hq : IsDecVisit b 0 q <;> by_cases hS : q ∈ S <;> simp [hq, hS]
  change (∑' u : List SpineStep × IncrementTree,
    if IsFirstHit u.1 x ∧ E u then (assemble u.1 u.2).weight else 0) ≤ _
  calc
    _ = ∑' T : IncrementTree, if P T then T.weight else 0 := hleft
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        ∑' T : IncrementTree,
          if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S' then T.weight else 0 := by
      apply tsum_exists_corner_le n N hN S' hS huniq
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        (∑' u : List SpineStep × IncrementTree,
          if IsFirstHit u.1 x ∧ upTo b (ascent u.1 x u.2) ∈ S then
            (assemble u.1 u.2).weight else 0) := by
      gcongr
    _ = ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        (ENNReal.ofReal (2 / ((x + 1) * (x + 2))) *
          ∑' q : List (IncrementTree × ℕ),
            if IsDecVisit b 0 q ∧ q ∈ S then decWeight 0 q else 0) := by rw [hlaw']
    _ = _ := by
      have hNR : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN
      have hden : (0 : ℝ) ≤ 2 * n + 1 - N := by linarith
      rw [ENNReal.ofReal_mul (div_nonneg (by norm_num) hden)]
      ring

private def addRoot (ε : SignType) (t : IncrementTree) :
    List (IncrementTree × SignType) × IncrementTree →
      List (IncrementTree × SignType) × IncrementTree
  | ([], B) => ([], .node ε t B)
  | ((P, δ) :: L, B) => ((.node ε t P, δ) :: L, B)

private def exploredAt : IncrementTree → ℕ → List (IncrementTree × SignType) × IncrementTree
  | .nil, _ => ([], .nil)
  | .node _ _ _, 0 => ([], .nil)
  | .node ε t s, k + 1 =>
      if k ≤ 2 * t.numNodes then
        ((.nil, ε) :: (exploredAt t k).1, (exploredAt t k).2)
      else
        addRoot ε t (exploredAt s (k - (2 * t.numNodes + 1)))

private lemma exploredAt_zero (T : IncrementTree) : exploredAt T 0 = ([], .nil) := by
  cases T <;> rfl

private lemma addRoot_ne_cons_nil (ε : SignType) (t : IncrementTree)
    (p : List (IncrementTree × SignType) × IncrementTree)
    (δ : SignType) (L : List (IncrementTree × SignType)) (B : IncrementTree) :
    addRoot ε t p ≠ ((.nil, δ) :: L, B) := by
  rcases p with ⟨Lp, Bp⟩
  cases Lp with
  | nil => simp [addRoot]
  | cons u Lp' =>
    rcases u with ⟨P, δ'⟩
    intro h
    rw [addRoot] at h
    injection h with h1 _
    injection h1 with h2 _
    injection h2 with h3 _
    cases P <;> simp at h3

private lemma addRoot_inj {ε ε' : SignType} {t t' : IncrementTree}
    {p p' : List (IncrementTree × SignType) × IncrementTree}
    (h : addRoot ε t p = addRoot ε' t' p') :
    ε = ε' ∧ t = t' ∧ p = p' := by
  rcases p with ⟨L, B⟩
  rcases p' with ⟨L', B'⟩
  cases L with
  | nil =>
    cases L' with
    | nil =>
      simp only [addRoot, Prod.mk.injEq] at h
      obtain ⟨_, hnode⟩ := h
      injection hnode with hε ht hB
      exact ⟨hε, ht, by simp [hB]⟩
    | cons u' L' =>
      simp [addRoot] at h
  | cons u L =>
    cases L' with
    | nil => simp [addRoot] at h
    | cons u' L' =>
      rcases u with ⟨P, δ⟩
      rcases u' with ⟨P', δ'⟩
      simp only [addRoot, Prod.mk.injEq, List.cons.injEq] at h
      obtain ⟨⟨⟨hPnode, hδ⟩, hL⟩, hB⟩ := h
      injection hPnode with hε ht hP
      exact ⟨hε, ht, by simp [hP, hδ, hL, hB]⟩

private lemma enterChild_tree (ε : SignType) (s : IncrementTree) (c : Corner) :
    (Corner.mk (⟨.nil, ε, s⟩ :: c.line) c.before c.after).tree = .node ε c.tree s := by
  simp [Corner.tree, assemble, join]

private lemma enterChild_time (ε : SignType) (s : IncrementTree) (c : Corner) :
    (Corner.mk (⟨.nil, ε, s⟩ :: c.line) c.before c.after).time = 1 + c.time := by
  simp [Corner.time, Nat.add_assoc]

private lemma enterChild_explored (ε : SignType) (s : IncrementTree) (c : Corner) :
    (Corner.mk (⟨.nil, ε, s⟩ :: c.line) c.before c.after).explored =
      ((.nil, ε) :: c.explored.1, c.explored.2) := rfl

private def addChildRoot (ε : SignType) (t : IncrementTree) (c : Corner) : Corner :=
  match c.line with
  | [] => ⟨[], .node ε t c.before, c.after⟩
  | a :: l => ⟨⟨.node ε t a.before, a.incr, a.after⟩ :: l, c.before, c.after⟩

private lemma addChildRoot_tree (ε : SignType) (t : IncrementTree) (c : Corner) :
    (addChildRoot ε t c).tree = .node ε t c.tree := by
  cases h : c.line with
  | nil => simp [addChildRoot, Corner.tree, h, assemble, join]
  | cons a l => simp [addChildRoot, Corner.tree, h, assemble, join]

private lemma addChildRoot_time (ε : SignType) (t : IncrementTree) (c : Corner) :
    (addChildRoot ε t c).time = 2 * t.numNodes + 2 + c.time := by
  cases h : c.line with
  | nil =>
    simp only [addChildRoot, Corner.time, h, List.map_nil, List.sum_nil, zero_add,
      BinaryTree.numNodes]
    omega
  | cons a l =>
    simp only [addChildRoot, Corner.time, h, List.map_cons, List.sum_cons, BinaryTree.numNodes]
    omega

private lemma addChildRoot_explored (ε : SignType) (t : IncrementTree) (c : Corner) :
    (addChildRoot ε t c).explored = addRoot ε t c.explored := by
  cases h : c.line with
  | nil => simp [addChildRoot, addRoot, Corner.explored, h]
  | cons a l => simp [addChildRoot, addRoot, Corner.explored, h]

private lemma exploredAt_spec (T : IncrementTree) :
    ∀ k, k ≤ 2 * T.numNodes →
      ∃ c : Corner, c.tree = T ∧ c.time = k ∧ c.explored = exploredAt T k := by
  induction T with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact ⟨⟨[], .nil, .nil⟩, rfl, rfl, rfl⟩
  | node ε t s iht ihs =>
    intro k hk
    cases k with
    | zero => exact ⟨⟨[], .nil, .node ε t s⟩, rfl, rfl, rfl⟩
    | succ k =>
      by_cases ht : k ≤ 2 * t.numNodes
      · obtain ⟨c, hct, hck, hce⟩ := iht k ht
        refine ⟨Corner.mk (⟨.nil, ε, s⟩ :: c.line) c.before c.after, ?_, ?_, ?_⟩
        · rw [enterChild_tree, hct]
        · rw [enterChild_time, hck]
          omega
        · rw [enterChild_explored, hce]
          simp only [exploredAt, ht, ↓reduceIte]
      · have hks : k - (2 * t.numNodes + 1) ≤ 2 * s.numNodes := by
          simp only [BinaryTree.numNodes] at hk
          omega
        obtain ⟨c, hct, hck, hce⟩ := ihs (k - (2 * t.numNodes + 1)) hks
        refine ⟨addChildRoot ε t c, ?_, ?_, ?_⟩
        · rw [addChildRoot_tree, hct]
        · rw [addChildRoot_time, hck]
          omega
        · rw [addChildRoot_explored, hce]
          simp only [exploredAt, ht, ↓reduceIte]

private lemma explored_eq_exploredAt {c : Corner} {T : IncrementTree} {k : ℕ}
    (htree : c.tree = T) (htime : c.time = k) :
    c.explored = exploredAt T k := by
  have hk : k ≤ 2 * T.numNodes := by
    rw [← htree, ← htime]
    exact Corner.time_le c
  obtain ⟨c₀, hc₀tree, hc₀time, hc₀exp⟩ := exploredAt_spec T k hk
  obtain ⟨d, _, hduniq⟩ := existsUnique_corner T k hk
  have hcc : c = d := hduniq c ⟨htree, htime⟩
  have hc0 : c₀ = d := hduniq c₀ ⟨hc₀tree, hc₀time⟩
  rw [hcc, ← hc0]
  exact hc₀exp

private lemma exploredAt_eq_of_eq : ∀ (T T' : IncrementTree) (N σ : ℕ),
    N ≤ 2 * T.numNodes → N ≤ 2 * T'.numNodes →
    exploredAt T N = exploredAt T' N → σ ≤ N →
    exploredAt T σ = exploredAt T' σ := by
  intro T
  induction T with
  | nil =>
    intro T' N σ hN hN' heq hσ
    have hN0 : N = 0 := by simp at hN; omega
    subst hN0
    have hσ0 : σ = 0 := by omega
    subst hσ0
    rw [exploredAt_zero, exploredAt_zero]
  | node ε t s iht ihs =>
    intro T' N σ hN hN' heq hσ
    cases N with
    | zero =>
      have hσ0 : σ = 0 := by omega
      subst hσ0
      rw [exploredAt_zero, exploredAt_zero]
    | succ k =>
      cases σ with
      | zero => rw [exploredAt_zero, exploredAt_zero]
      | succ j =>
        have hjN : j ≤ k := by omega
        cases T' with
        | nil =>
          simp only [BinaryTree.numNodes] at hN'
          omega
        | node ε' t' s' =>
          by_cases ht : k ≤ 2 * t.numNodes
          · have h1 : exploredAt (.node ε t s) (k + 1) =
                ((.nil, ε) :: (exploredAt t k).1, (exploredAt t k).2) := by
              simp only [exploredAt, ht, ↓reduceIte]
            rw [h1] at heq
            by_cases ht' : k ≤ 2 * t'.numNodes
            · have h2 : exploredAt (.node ε' t' s') (k + 1) =
                  ((.nil, ε') :: (exploredAt t' k).1, (exploredAt t' k).2) := by
                simp only [exploredAt, ht', ↓reduceIte]
              rw [h2] at heq
              obtain ⟨hL, hB⟩ := Prod.mk.inj heq
              obtain ⟨hhead, htail⟩ := List.cons.inj hL
              obtain ⟨_, hε_eq⟩ := Prod.mk.inj hhead
              have hexpl_t : exploredAt t k = exploredAt t' k :=
                Prod.ext htail hB
              have hj := iht t' k j ht ht' hexpl_t hjN
              have hj1 : j ≤ 2 * t.numNodes := by omega
              have hj2 : j ≤ 2 * t'.numNodes := by omega
              have h1j : exploredAt (.node ε t s) (j + 1) =
                  ((.nil, ε) :: (exploredAt t j).1, (exploredAt t j).2) := by
                simp only [exploredAt, hj1, ↓reduceIte]
              have h2j : exploredAt (.node ε' t' s') (j + 1) =
                  ((.nil, ε') :: (exploredAt t' j).1, (exploredAt t' j).2) := by
                simp only [exploredAt, hj2, ↓reduceIte]
              rw [h1j, h2j, hε_eq, hj]
            · have h2 : exploredAt (.node ε' t' s') (k + 1) =
                  addRoot ε' t' (exploredAt s' (k - (2 * t'.numNodes + 1))) := by
                simp only [exploredAt, ht', ↓reduceIte]
              rw [h2] at heq
              exact absurd heq.symm (addRoot_ne_cons_nil ε' t' _ ε _ _)
          · have h1 : exploredAt (.node ε t s) (k + 1) =
                addRoot ε t (exploredAt s (k - (2 * t.numNodes + 1))) := by
              simp only [exploredAt, ht, ↓reduceIte]
            rw [h1] at heq
            by_cases ht' : k ≤ 2 * t'.numNodes
            · have h2 : exploredAt (.node ε' t' s') (k + 1) =
                  ((.nil, ε') :: (exploredAt t' k).1, (exploredAt t' k).2) := by
                simp only [exploredAt, ht', ↓reduceIte]
              rw [h2] at heq
              exact absurd heq (addRoot_ne_cons_nil ε t _ ε' _ _)
            · have h2 : exploredAt (.node ε' t' s') (k + 1) =
                  addRoot ε' t' (exploredAt s' (k - (2 * t'.numNodes + 1))) := by
                simp only [exploredAt, ht', ↓reduceIte]
              rw [h2] at heq
              obtain ⟨hε, ht_eq, hexpl_s⟩ := addRoot_inj heq
              cases hε
              cases ht_eq
              have hm : k - (2 * t.numNodes + 1) ≤ 2 * s.numNodes := by
                simp only [BinaryTree.numNodes] at hN
                omega
              have hm' : k - (2 * t.numNodes + 1) ≤ 2 * s'.numNodes := by
                simp only [BinaryTree.numNodes] at hN'
                omega
              by_cases hj : j ≤ 2 * t.numNodes
              · have h1j : exploredAt (.node ε t s) (j + 1) =
                    ((.nil, ε) :: (exploredAt t j).1, (exploredAt t j).2) := by
                  simp only [exploredAt, hj, ↓reduceIte]
                have h2j : exploredAt (.node ε t s') (j + 1) =
                    ((.nil, ε) :: (exploredAt t j).1, (exploredAt t j).2) := by
                  simp only [exploredAt, hj, ↓reduceIte]
                rw [h1j, h2j]
              · have hj' : j - (2 * t.numNodes + 1) ≤ k - (2 * t.numNodes + 1) := by omega
                have hjt : exploredAt s (j - (2 * t.numNodes + 1)) =
                    exploredAt s' (j - (2 * t.numNodes + 1)) :=
                  ihs s' (k - (2 * t.numNodes + 1)) (j - (2 * t.numNodes + 1)) hm hm' hexpl_s hj'
                have h1j : exploredAt (.node ε t s) (j + 1) =
                    addRoot ε t (exploredAt s (j - (2 * t.numNodes + 1))) := by
                  simp only [exploredAt, hj, ↓reduceIte]
                have h2j : exploredAt (.node ε t s') (j + 1) =
                    addRoot ε t (exploredAt s' (j - (2 * t.numNodes + 1))) := by
                  simp only [exploredAt, hj, ↓reduceIte]
                rw [h1j, h2j, hjt]

open scoped Classical in
/-- **Long returns are rare.** For a constant `C > 0`, the total weight of the trees with `n` edges
and root label `x` whose contour first hits `0` by the time `N₁`, and is back at the first vertex
of label `b` of the line of that zero only after the time `N`, is at most
`C b ^ 2 / ((2 n + 1 - N) x ^ 2 √(N - N₁))`. -/
theorem exists_tsum_isFirstHit_lt_exploreTime_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n N₁ N x b : ℕ, 1 ≤ b → b ≤ x → N₁ < N → N ≤ 2 * n →
    ∑' u : List SpineStep × IncrementTree, (if IsFirstHit u.1 x ∧ (assemble u.1 u.2).numNodes = n ∧
        (exploredLabels u.1 x).length ≤ N₁ ∧
          N < (exploredLabels u.1 x).length + exploreTime (upTo b (ascent u.1 x u.2)) then
          (assemble u.1 u.2).weight else 0) ≤
      ENNReal.ofReal (C * b ^ 2 / ((2 * n + 1 - N) * x ^ 2 * √(N - N₁))) := by
  obtain ⟨C₁, hC₁, hbound⟩ := exists_tsum_lt_exploreTime_le
  refine ⟨4 * C₁, by positivity, ?_⟩
  intro n N₁ N x b hb hbx hNN₁ hN
  classical
  let E0 : List SpineStep × IncrementTree → Prop := fun u =>
    (exploredLabels u.1 x).length ≤ N₁ ∧
      N < (exploredLabels u.1 x).length + exploreTime (upTo b (ascent u.1 x u.2))
  let E : List SpineStep × IncrementTree → Prop := fun u =>
    (assemble u.1 u.2).numNodes = n ∧ E0 u
  let S' : Set (List (IncrementTree × SignType) × IncrementTree) :=
    {p | ∃ c : Corner, c.time = N ∧ p = c.explored ∧
      ∃ u : List SpineStep × IncrementTree, IsFirstHit u.1 x ∧ c.tree = assemble u.1 u.2 ∧ E0 u}
  let P : IncrementTree → Prop := fun T => T.numNodes = n ∧
    ∃ c : Corner, c.tree = T ∧ c.explored ∈ S'
  have claim : ∀ c' : Corner, c'.explored ∈ S' →
      c'.time = N ∧ ∃ u' : List SpineStep × IncrementTree,
        IsFirstHit u'.1 x ∧ c'.tree = assemble u'.1 u'.2 ∧ E0 u' := by
    intro c' hc'
    rcases hc' with ⟨c, hcN, hceq, u, hu, hcT, hE0u⟩
    have hc'time : c'.time = N := by
      rw [← hcN]
      exact corner_time_eq_of_explored hceq
    have hcNle : N ≤ 2 * c.tree.numNodes := by
      rw [← hcN]; exact Corner.time_le c
    have hc'Nle : N ≤ 2 * c'.tree.numNodes := by
      rw [← hc'time]; exact Corner.time_le c'
    have hexplN : exploredAt c.tree N = exploredAt c'.tree N := by
      rw [← explored_eq_exploredAt (c := c) rfl hcN,
        ← explored_eq_exploredAt (c := c') rfl hc'time]
      exact hceq.symm
    have hσN : (exploredLabels u.1 x).length ≤ N := by
      have := hE0u.1
      omega
    have hexplσ : exploredAt c.tree (exploredLabels u.1 x).length =
        exploredAt c'.tree (exploredLabels u.1 x).length :=
      exploredAt_eq_of_eq c.tree c'.tree N (exploredLabels u.1 x).length hcNle hc'Nle hexplN hσN
    let d : Corner := ⟨u.1, .nil, u.2⟩
    have hd_tree : d.tree = c.tree := by
      rw [hcT]
      simp [d, Corner.tree, join]
    have hd_time : d.time = (exploredLabels u.1 x).length := by
      have h := length_exploredLabels u.1 (x : ℤ)
      simp only [d, Corner.time, BinaryTree.numNodes, mul_zero, add_zero]
      exact h.symm
    have hd_explored : d.explored = exploredAt c.tree (exploredLabels u.1 x).length := by
      have h := explored_eq_exploredAt (c := d) rfl hd_time
      rwa [hd_tree] at h
    have hσle : (exploredLabels u.1 x).length ≤ 2 * c'.tree.numNodes := hσN.trans hc'Nle
    obtain ⟨d', ⟨hd'_tree, hd'_time⟩, hd'_uniq⟩ :=
      existsUnique_corner c'.tree (exploredLabels u.1 x).length hσle
    have hd'_explored : d'.explored = d.explored := by
      have h := explored_eq_exploredAt (c := d') rfl hd'_time
      rw [hd'_tree] at h
      rw [h, ← hexplσ, ← hd_explored]
    have hd'_before : d'.before = .nil := by
      have h := congrArg Prod.snd hd'_explored
      simpa [d, Corner.explored] using h
    have hd'_line : d'.line.map (fun a => (a.before, a.incr)) =
        u.1.map (fun a => (a.before, a.incr)) := by
      have h := congrArg Prod.fst hd'_explored
      simpa [d, Corner.explored] using h
    have hu'_first : IsFirstHit d'.line x :=
      isFirstHit_of_map_eq hd'_line.symm hu
    have hT'_assemble : c'.tree = assemble d'.line d'.after := by
      rw [← hd'_tree]
      simp [Corner.tree, hd'_before, join]
    have hσ' : (exploredLabels d'.line x).length = (exploredLabels u.1 x).length := by
      rw [exploredLabels_eq_of_map_eq hd'_line]
    have hρ'bound : N < (exploredLabels d'.line x).length +
        exploreTime (upTo b (ascent d'.line x d'.after)) := by
      by_contra hnot
      rw [not_lt] at hnot
      set ρ' := (exploredLabels d'.line x).length +
        exploreTime (upTo b (ascent d'.line x d'.after)) with hρ'def
      have hρ'le : ρ' ≤ N := hnot
      have hρ'le' : ρ' ≤ 2 * c'.tree.numNodes := hρ'le.trans hc'Nle
      obtain ⟨r', ⟨hr'_tree, hr'_time⟩, hr'_uniq⟩ :=
        existsUnique_corner c'.tree ρ' hρ'le'
      have hbxZ : b ≤ ((x : ℤ)).toNat := by simpa using hbx
      have hmem : b ∈ (ascent d'.line (x : ℤ) d'.after).map Prod.snd :=
        mem_ascent_of_firstHit hb hbxZ hu'_first
      obtain ⟨l₁, a, l'', hl, hlabel, hq⟩ := exists_return_decomposition hmem
      have hrc_tree : (returnCorner l₁ a l'' d'.after).tree = c'.tree := by
        rw [returnCorner_tree, ← hl, ← hT'_assemble]
      have hrc_time : (returnCorner l₁ a l'' d'.after).time = ρ' := by
        rw [returnCorner_time l₁ a l'' d'.after (x : ℤ), ← hl, ← hq]
      have hr' : r' = returnCorner l₁ a l'' d'.after :=
        (hr'_uniq _ ⟨hrc_tree, hrc_time⟩).symm
      have hr'_mem : r'.explored ∈ returnExplored N x b Set.univ := by
        refine ⟨l₁, a, l'', d'.after, hlabel, ?_, ?_, trivial, ?_, ?_⟩
        · rw [← hl]; exact hu'_first
        · rw [← hl]; exact hq
        · rw [hrc_time]; exact hρ'le
        · rw [hr']
      have hρ'T : ρ' ≤ 2 * c.tree.numNodes := hρ'le.trans hcNle
      obtain ⟨r, ⟨hr_tree, hr_time⟩, _⟩ := existsUnique_corner c.tree ρ' hρ'T
      have hr_explored : exploredAt c.tree ρ' = exploredAt c'.tree ρ' :=
        exploredAt_eq_of_eq c.tree c'.tree N ρ' hcNle hc'Nle hexplN hρ'le
      have hr_exp_eq : r.explored = r'.explored := by
        have h1 := explored_eq_exploredAt (c := r) hr_tree hr_time
        have h2 := explored_eq_exploredAt (c := r') hr'_tree hr'_time
        rw [h1, h2, hr_explored]
      have hr_mem : r.explored ∈ returnExplored N x b Set.univ := by
        rw [hr_exp_eq]
        exact hr'_mem
      obtain ⟨v, hv_first, hv_tree, _, hv_time, _⟩ :=
        exists_data_of_returnExplored hr_mem
      have huv : v = u :=
        (bijOn_assemble x).injOn hv_first hu
          (hv_tree.symm.trans (hr_tree.trans hcT))
      rw [huv] at hv_time
      omega
    refine ⟨hc'time, (d'.line, d'.after), hu'_first, hT'_assemble, ?_⟩
    exact ⟨by rw [hσ']; exact hE0u.1, hρ'bound⟩
  have hS : ∀ c : Corner, c.explored ∈ S' → c.time ≤ N :=
    fun c hc => (claim c hc).1.le
  have huniq : ∀ c c' : Corner, c.tree = c'.tree →
      c.explored ∈ S' → c'.explored ∈ S' → c = c' := by
    intro c c' htree hc hc'
    have hctime : c.time = N := (claim c hc).1
    have hc'time : c'.time = N := (claim c' hc').1
    have hNle : N ≤ 2 * c.tree.numNodes := by
      rw [← hctime]; exact Corner.time_le c
    obtain ⟨d, ⟨hd_tree, hd_time⟩, hduniq⟩ := existsUnique_corner c.tree N hNle
    have hcd : c = d := hduniq c ⟨rfl, hctime⟩
    have hc'd : c' = d := hduniq c' ⟨htree.symm, hc'time⟩
    exact hcd.trans hc'd.symm
  have hnotPos {T : IncrementTree} (hT : ∃ c : Corner, c.tree = T ∧ c.explored ∈ S') :
      ¬T.AllPos x := by
    obtain ⟨c, hct, hc⟩ := hT
    obtain ⟨_, u, hu, hcu, _⟩ := claim c hc
    rw [← hct, hcu]
    exact (bijOn_assemble x).mapsTo hu
  have hEP (u : List SpineStep × IncrementTree) (hu : IsFirstHit u.1 x) :
      E u ↔ P (assemble u.1 u.2) := by
    constructor
    · rintro ⟨hn, hE0u⟩
      refine ⟨hn, ?_⟩
      have hNle : N ≤ 2 * (assemble u.1 u.2).numNodes := by
        rw [hn]; exact hN
      obtain ⟨c, ⟨hc_tree, hc_time⟩, _⟩ := existsUnique_corner (assemble u.1 u.2) N hNle
      exact ⟨c, hc_tree, c, hc_time, rfl, u, hu, hc_tree, hE0u⟩
    · rintro ⟨hn, c, hct, hc⟩
      obtain ⟨_, v, hv, hcv, hE0v⟩ := claim c hc
      have hvu : v = u := (bijOn_assemble x).injOn hv hu (hcv.symm.trans hct)
      cases hvu
      exact ⟨hn, hE0v⟩
  have hleft : (∑' u : List SpineStep × IncrementTree,
      if IsFirstHit u.1 x ∧ E u then (assemble u.1 u.2).weight else 0) =
      ∑' T : IncrementTree, if P T then T.weight else 0 := by
    let W : List SpineStep × IncrementTree → ℝ≥0∞ := fun u =>
      if E u then (assemble u.1 u.2).weight else 0
    let V : IncrementTree → ℝ≥0∞ := fun T => if P T then T.weight else 0
    have htransport := tsum_firstHit_eq x W V (fun u hu => by
      by_cases hEu : E u
      · have hPu := (hEP u hu).mp hEu
        simp [W, V, hEu, hPu]
      · have hPu : ¬P (assemble u.1 u.2) := fun hP => hEu ((hEP u hu).mpr hP)
        simp [W, V, hEu, hPu])
    calc
      (∑' u : List SpineStep × IncrementTree,
        if IsFirstHit u.1 x ∧ E u then (assemble u.1 u.2).weight else 0) =
          ∑' u : List SpineStep × IncrementTree,
            if IsFirstHit u.1 x then W u else 0 := by
        apply tsum_congr
        intro u
        by_cases hu : IsFirstHit u.1 x <;> by_cases hEu : E u <;>
          simp [W, hu, hEu]
      _ = ∑' T : IncrementTree, if ¬T.AllPos x then V T else 0 := htransport
      _ = ∑' T : IncrementTree, if P T then T.weight else 0 := by
        apply tsum_congr
        intro T
        by_cases hT : P T
        · have hpos := hnotPos hT.2
          simp [V, hT, hpos]
        · simp [V, hT]
  have hright : (∑' T : IncrementTree,
      if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S' then T.weight else 0) ≤
      ∑' u : List SpineStep × IncrementTree,
        if IsFirstHit u.1 x ∧ E0 u then (assemble u.1 u.2).weight else 0 := by
    let W : List SpineStep × IncrementTree → ℝ≥0∞ := fun u =>
      if E0 u then (assemble u.1 u.2).weight else 0
    let V : IncrementTree → ℝ≥0∞ := fun T =>
      if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S' then T.weight else 0
    have hVW (u : List SpineStep × IncrementTree) (hu : IsFirstHit u.1 x) :
        V (assemble u.1 u.2) ≤ W u := by
      by_cases hex : ∃ c : Corner, c.tree = assemble u.1 u.2 ∧ c.explored ∈ S'
      · obtain ⟨c, hct, hc⟩ := hex
        have hex' : ∃ c : Corner, c.tree = assemble u.1 u.2 ∧ c.explored ∈ S' := ⟨c, hct, hc⟩
        obtain ⟨_, v, hv, hcv, hE0v⟩ := claim c hc
        have hvu : v = u := (bijOn_assemble x).injOn hv hu (hcv.symm.trans hct)
        rw [hvu] at hE0v
        simp [V, W, hex', hE0v]
      · simp [V, W, hex]
    calc
      (∑' T : IncrementTree,
        if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S' then T.weight else 0) =
          ∑' T : IncrementTree, if ¬T.AllPos x then V T else 0 := by
        apply tsum_congr
        intro T
        by_cases hex : ∃ c : Corner, c.tree = T ∧ c.explored ∈ S'
        · have hpos := hnotPos hex
          simp [V, hex, hpos]
        · simp [V, hex]
      _ ≤ ∑' u : List SpineStep × IncrementTree,
          if IsFirstHit u.1 x then W u else 0 := tsum_firstHit_le x W V hVW
      _ = ∑' u : List SpineStep × IncrementTree,
          if IsFirstHit u.1 x ∧ E0 u then (assemble u.1 u.2).weight else 0 := by
        apply tsum_congr
        intro u
        by_cases hu : IsFirstHit u.1 x <;> by_cases hE : E0 u <;> simp [W, hu, hE]
  have htail :
      (∑' u : List SpineStep × IncrementTree,
        if IsFirstHit u.1 x ∧ E0 u then (assemble u.1 u.2).weight else 0) ≤
      ∑' u : List SpineStep × IncrementTree,
        if IsFirstHit u.1 x ∧ N - N₁ < exploreTime (upTo b (ascent u.1 x u.2)) then
          (assemble u.1 u.2).weight else 0 := by
    apply ENNReal.tsum_le_tsum
    intro u
    by_cases h1 : IsFirstHit u.1 x
    · by_cases h2 : E0 u
      · have hlt : N - N₁ < exploreTime (upTo b (ascent u.1 x u.2)) := by
          obtain ⟨hσ, hρ⟩ := h2
          omega
        simp [h1, h2, hlt]
      · simp [h1, h2]
    · simp [h1]
  have hlaw := tsum_isFirstHit_upTo_ascent x b hb hbx
    (fun q => if N - N₁ < exploreTime q then 1 else 0)
  simp only [← weight_assemble] at hlaw
  have hlaw' : (∑' u : List SpineStep × IncrementTree,
      if IsFirstHit u.1 x ∧ N - N₁ < exploreTime (upTo b (ascent u.1 x u.2)) then
        (assemble u.1 u.2).weight else 0) =
      ENNReal.ofReal (2 / ((x + 1) * (x + 2))) *
        ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit b 0 q ∧ N - N₁ < exploreTime q then decWeight 0 q else 0 := by
    calc
      (∑' u : List SpineStep × IncrementTree,
        if IsFirstHit u.1 x ∧ N - N₁ < exploreTime (upTo b (ascent u.1 x u.2)) then
          (assemble u.1 u.2).weight else 0) =
          ∑' u : List SpineStep × IncrementTree, if IsFirstHit u.1 x then
            (assemble u.1 u.2).weight *
              (if N - N₁ < exploreTime (upTo b (ascent u.1 x u.2)) then 1 else 0) else 0 := by
        apply tsum_congr
        intro u
        by_cases hu : IsFirstHit u.1 x <;>
          by_cases hq : N - N₁ < exploreTime (upTo b (ascent u.1 x u.2)) <;> simp [hu, hq]
      _ = _ := hlaw
      _ = _ := by
        apply congrArg (ENNReal.ofReal (2 / ((x + 1) * (x + 2))) * ·)
        apply tsum_congr
        intro q
        by_cases hq : IsDecVisit b 0 q <;> by_cases hq' : N - N₁ < exploreTime q <;>
          simp [hq, hq']
  have hdec := hbound b (N - N₁) (by omega)
  rw [Nat.cast_sub (Nat.le_of_lt hNN₁)] at hdec
  calc
    (∑' u : List SpineStep × IncrementTree,
      if IsFirstHit u.1 x ∧ E u then (assemble u.1 u.2).weight else 0) =
        ∑' T : IncrementTree, if P T then T.weight else 0 := hleft
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        ∑' T : IncrementTree,
          if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S' then T.weight else 0 := by
      apply tsum_exists_corner_le n N hN S' hS huniq
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        (∑' u : List SpineStep × IncrementTree,
          if IsFirstHit u.1 x ∧ E0 u then (assemble u.1 u.2).weight else 0) := by
      gcongr
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        (∑' u : List SpineStep × IncrementTree,
          if IsFirstHit u.1 x ∧ N - N₁ < exploreTime (upTo b (ascent u.1 x u.2)) then
            (assemble u.1 u.2).weight else 0) := by
      gcongr
    _ = ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        (ENNReal.ofReal (2 / ((x + 1) * (x + 2))) *
          ∑' q : List (IncrementTree × ℕ),
            if IsDecVisit b 0 q ∧ N - N₁ < exploreTime q then decWeight 0 q else 0) := by
      rw [hlaw']
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        (ENNReal.ofReal (2 / ((x + 1) * (x + 2))) *
          ENNReal.ofReal (C₁ * b ^ 2 / √(N - N₁))) := by
      gcongr
    _ ≤ ENNReal.ofReal (4 * C₁ * b ^ 2 / ((2 * n + 1 - N) * x ^ 2 * √(N - N₁))) := by
      have hA : (0 : ℝ) ≤ 2 / (2 * n + 1 - N) := by
        have hNR : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN
        apply div_nonneg (by norm_num)
        linarith
      have hB : (0 : ℝ) ≤ 2 / ((x + 1) * (x + 2)) := by
        apply div_nonneg (by norm_num)
        positivity
      rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (le_trans hb hbx)
      have hBle : 2 / ((x + 1 : ℝ) * (x + 2)) ≤ 2 / (x : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith [hx1]
      calc
        (2 / (2 * n + 1 - N)) * (2 / ((x + 1 : ℝ) * (x + 2)) * (C₁ * b ^ 2 / √(N - N₁)))
            ≤ (2 / (2 * n + 1 - N)) * (2 / (x : ℝ) ^ 2 * (C₁ * b ^ 2 / √(N - N₁))) := by
              gcongr
        _ = 4 * C₁ * b ^ 2 / ((2 * n + 1 - N) * x ^ 2 * √(N - N₁)) := by
              have hd1 : (2 * n + 1 - N : ℝ) ≠ 0 := by
                have hNR : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN
                linarith
              have hd2 : (x : ℝ) ^ 2 ≠ 0 := by positivity
              have hd3 : √(N - N₁) ≠ 0 := by
                have hNsub' : (0 : ℝ) < (N : ℝ) - N₁ := by
                  have : (N₁ : ℝ) < N := by exact_mod_cast hNN₁
                  linarith
                exact ne_of_gt (Real.sqrt_pos.2 hNsub')
              field_simp [hd1, hd2, hd3]
              ring

end IncrementTree

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FirstHit
public import BrownianMap.Quadrangulations.ForestSize
public import BrownianMap.Quadrangulations.FreeTreeEstimates

/-!
# Corners of an increment tree and prefix transfer

A corner of an increment tree is described by its ancestral line and the split of the children of
its vertex. There is one corner at each contour time. The sum over the trees with `n` edges of a
function of the explored part at the corners is controlled by the sum over all trees (prefix
transfer).
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap.IncrementTree

/-- A corner of a tree: the ancestral line of its vertex, the children of this vertex that the
contour has explored before the corner, and the other children, both seen as trees with this vertex
as root. -/
structure Corner where
  /-- The ancestral line of the vertex, from the root. -/
  line : List SpineStep
  /-- The children explored before the corner. -/
  before : IncrementTree
  /-- The children explored after the corner. -/
  after : IncrementTree

/-- The tree of which `c` is a corner. -/
def Corner.tree (c : Corner) : IncrementTree := assemble c.line (join c.before c.after)

/-- What the contour has explored at the corner: at each vertex of the ancestral line the children
before the line and the increment of the next edge, then the children explored at the last vertex.
-/
def Corner.explored (c : Corner) : List (IncrementTree × SignType) × IncrementTree :=
  (c.line.map fun a => (a.before, a.incr), c.before)

/-- The time of the corner on the contour. -/
def Corner.time (c : Corner) : ℕ :=
  (c.line.map fun a => 2 * a.before.numNodes + 1).sum + 2 * c.before.numNodes

private lemma numNodes_assemble (l : List SpineStep) (R : IncrementTree) :
    (assemble l R).numNodes =
      (l.map fun a => a.before.numNodes + a.after.numNodes + 1).sum + R.numNodes := by
  induction l with
  | nil => simp [assemble]
  | cons a l ih =>
    simp only [assemble, numNodes_join, BinaryTree.numNodes, ih, List.map_cons, List.sum_cons]
    omega

private lemma numNodes_join_assemble (l : List SpineStep) (P Q : IncrementTree) :
    (assemble l (join P Q)).numNodes =
      (l.map fun a => a.before.numNodes + a.after.numNodes + 1).sum + P.numNodes + Q.numNodes := by
  rw [numNodes_assemble, numNodes_join]
  omega

private lemma numNodes_join_nil (T : IncrementTree) : (join .nil T).numNodes = T.numNodes := by
  rfl

private lemma join_nil (T : IncrementTree) : join .nil T = T := rfl

private lemma join_node (ε : SignType) (t s S : IncrementTree) :
    join (.node ε t s) S = .node ε t (join s S) := rfl

private def addChildRoot (ε : SignType) (t : IncrementTree) (c : Corner) : Corner :=
  match c.line with
  | [] => ⟨[], .node ε t c.before, c.after⟩
  | a :: l => ⟨⟨.node ε t a.before, a.incr, a.after⟩ :: l, c.before, c.after⟩

private lemma addChildRoot_tree (ε : SignType) (t : IncrementTree) (c : Corner) :
    (addChildRoot ε t c).tree = .node ε t c.tree := by
  cases h : c.line with
  | nil =>
    simp [addChildRoot, Corner.tree, h, assemble, join_node]
  | cons a l =>
    simp [addChildRoot, Corner.tree, h, assemble, join_node]

private lemma addChildRoot_time (ε : SignType) (t : IncrementTree) (c : Corner) :
    (addChildRoot ε t c).time = 2 * t.numNodes + 2 + c.time := by
  cases h : c.line with
  | nil =>
    simp [addChildRoot, Corner.time, h, BinaryTree.numNodes]
    omega
  | cons a l =>
    simp [addChildRoot, Corner.time, h, BinaryTree.numNodes]
    omega

private lemma time_cons (a : SpineStep) (l : List SpineStep) (P Q : IncrementTree) :
    (Corner.mk (a :: l) P Q).time =
      (2 * a.before.numNodes + 1) + (Corner.mk l P Q).time := by
  simp [Corner.time]
  omega

private def enterChild (ε : SignType) (s : IncrementTree) (c : Corner) : Corner :=
  ⟨⟨.nil, ε, s⟩ :: c.line, c.before, c.after⟩

private lemma enterChild_tree (ε : SignType) (s : IncrementTree) (c : Corner) :
    (enterChild ε s c).tree = .node ε c.tree s := by
  simp [enterChild, Corner.tree, assemble, join_nil]

private lemma enterChild_time (ε : SignType) (s : IncrementTree) (c : Corner) :
    (enterChild ε s c).time = 1 + c.time := by
  rw [show enterChild ε s c = Corner.mk (⟨.nil, ε, s⟩ :: c.line) c.before c.after from rfl]
  rw [time_cons]
  simp

private def cornerAt : IncrementTree → ℕ → Corner
  | .nil, _ => ⟨[], .nil, .nil⟩
  | .node ε t s, 0 => ⟨[], .nil, .node ε t s⟩
  | .node ε t s, k + 1 =>
      if k ≤ 2 * t.numNodes then
        enterChild ε s (cornerAt t k)
      else
        addChildRoot ε t (cornerAt s (k - (2 * t.numNodes + 1)))

private lemma time_add_unexplored (l : List SpineStep) (P Q : IncrementTree) :
    ((l.map fun a => 2 * a.before.numNodes + 1).sum + 2 * P.numNodes) +
      ((l.map fun a => 2 * a.after.numNodes + 1).sum + 2 * Q.numNodes) =
        2 * (assemble l (join P Q)).numNodes := by
  induction l with
  | nil =>
    simp [assemble, numNodes_join]
    ring
  | cons a l ih =>
    rw [assemble, numNodes_join, BinaryTree.numNodes]
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma time_le_aux (c : Corner) : c.time ≤ 2 * c.tree.numNodes := by
  have h := time_add_unexplored c.line c.before c.after
  change (c.line.map fun a => 2 * a.before.numNodes + 1).sum + 2 * c.before.numNodes ≤
    2 * (assemble c.line (join c.before c.after)).numNodes
  omega

private lemma cornerAt_spec (T : IncrementTree) :
    ∀ k, k ≤ 2 * T.numNodes → (cornerAt T k).tree = T ∧ (cornerAt T k).time = k := by
  induction T with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [cornerAt, Corner.tree, Corner.time, assemble, join_nil]
  | node ε t s iht ihs =>
    intro k hk
    cases k with
    | zero =>
      simp [cornerAt, Corner.tree, Corner.time, assemble, join_nil]
    | succ k =>
      by_cases ht : k ≤ 2 * t.numNodes
      · have h1 := iht k ht
        simp only [cornerAt, ht, ↓reduceIte]
        constructor
        · rw [enterChild_tree, h1.1]
        · rw [enterChild_time, h1.2]
          omega
      · have hks : k - (2 * t.numNodes + 1) ≤ 2 * s.numNodes := by
          simp only [BinaryTree.numNodes] at hk
          omega
        have h2 := ihs (k - (2 * t.numNodes + 1)) hks
        simp only [cornerAt, ht, ↓reduceIte]
        constructor
        · rw [addChildRoot_tree, h2.1]
        · rw [addChildRoot_time, h2.2]
          omega

private lemma join_eq_nil_iff (P Q : IncrementTree) :
    join P Q = .nil ↔ P = .nil ∧ Q = .nil := by
  cases P <;> simp [join]

private lemma corner_eq_cornerAt (T : IncrementTree) :
    ∀ c : Corner, c.tree = T → c = cornerAt T c.time := by
  induction T with
  | nil =>
    intro c hc
    rcases c with ⟨line, P, Q⟩
    cases line with
    | nil =>
      cases P with
      | nil =>
        have hQ : Q = .nil := by simpa [Corner.tree, assemble, join] using hc
        rw [hQ]
        simp [cornerAt]
      | node δ p q =>
        have h := (join_eq_nil_iff (.node δ p q) Q).1 (by
          simpa [Corner.tree, assemble] using hc)
        simp at h
    | cons a l =>
      rcases a with ⟨b, δ, aft⟩
      have h : join b (.node δ (assemble l (join P Q)) aft) = .nil := by
        simpa [Corner.tree, assemble] using hc
      cases b <;> simp [join] at h
  | node ε t s iht ihs =>
    intro c hc
    rcases c with ⟨line, P, Q⟩
    cases line with
    | nil =>
      cases P with
      | nil =>
        have hQ : Q = .node ε t s := by simpa [Corner.tree, assemble, join] using hc
        rw [hQ]
        simp [cornerAt, Corner.time]
      | node γ p q =>
        have h : join (.node γ p q) Q = .node ε t s := by
          simpa [Corner.tree, assemble] using hc
        simp only [join] at h
        injection h with hγ hp hq
        rw [hγ, hp]
        let c' : Corner := ⟨[], q, Q⟩
        have hc's : c'.tree = s := by simpa [c', Corner.tree, assemble, join] using hq
        have ih := ihs c' hc's
        have htime : (Corner.mk [] (.node ε t q) Q).time =
            2 * t.numNodes + 2 + c'.time := by
          simp [Corner.time, c', BinaryTree.numNodes]
          omega
        have hpos : 0 < (Corner.mk [] (.node ε t q) Q).time := by
          rw [htime]
          omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
        rw [hk] at htime ⊢
        have hnot : ¬ k ≤ 2 * t.numNodes := by
          omega
        simp only [cornerAt, hnot, ↓reduceIte]
        have hsub : k - (2 * t.numNodes + 1) = c'.time := by
          omega
        rw [hsub, ← ih]
        simp [addChildRoot, c']
    | cons a l =>
      rcases a with ⟨b, δ, aft⟩
      cases b with
      | nil =>
        have h : BinaryTree.node δ (assemble l (join P Q)) aft = .node ε t s := by
          simpa [Corner.tree, assemble, join_nil] using hc
        injection h with hδ hX haft
        rw [hδ, haft]
        let c' : Corner := ⟨l, P, Q⟩
        have hc't : c'.tree = t := by simpa [c', Corner.tree] using hX
        have iht' := iht c' hc't
        have htime : (Corner.mk (⟨.nil, ε, s⟩ :: l) P Q).time = 1 + c'.time := by
          rw [show Corner.mk (⟨.nil, ε, s⟩ :: l) P Q = enterChild ε s c' from rfl]
          rw [enterChild_time]
        have hck : (Corner.mk (⟨.nil, ε, s⟩ :: l) P Q).time = c'.time + 1 := by
          rw [htime]
          omega
        rw [hck]
        have htle : c'.time ≤ 2 * t.numNodes := by
          simpa [hc't] using time_le_aux c'
        simp only [cornerAt, htle, ↓reduceIte]
        rw [← iht']
        rfl
      | node γ p q =>
        have h : join (.node γ p q) (.node δ (assemble l (join P Q)) aft) = .node ε t s := by
          simpa [Corner.tree, assemble] using hc
        simp only [join] at h
        injection h with hγ hp hjoin
        rw [hγ, hp]
        let c' : Corner := ⟨⟨q, δ, aft⟩ :: l, P, Q⟩
        have hc's : c'.tree = s := by
          simpa [c', Corner.tree, assemble] using hjoin
        have ihs' := ihs c' hc's
        have htime : (Corner.mk (⟨.node ε t q, δ, aft⟩ :: l) P Q).time =
            2 * t.numNodes + 2 + c'.time := by
          rw [show Corner.mk (⟨.node ε t q, δ, aft⟩ :: l) P Q = addChildRoot ε t c' from rfl]
          rw [addChildRoot_time]
        have hck : (Corner.mk (⟨.node ε t q, δ, aft⟩ :: l) P Q).time =
            (2 * t.numNodes + 1 + c'.time) + 1 := by
          rw [htime]
          omega
        rw [hck]
        have hnot : ¬ (2 * t.numNodes + 1 + c'.time) ≤ 2 * t.numNodes := by
          omega
        simp only [cornerAt, hnot, ↓reduceIte]
        have hsub : (2 * t.numNodes + 1 + c'.time) - (2 * t.numNodes + 1) = c'.time := by
          omega
        rw [hsub, ← ihs']
        rfl

private lemma contourLabels_nil' (x : ℤ) : contourLabels .nil x = [x] := rfl

private lemma contourLabels_node' (ε : SignType) (t s : IncrementTree) (x : ℤ) :
    contourLabels (.node ε t s) x = x :: (contourLabels t (x + ε) ++ contourLabels s x) := rfl

private lemma contourLabels_ne_nil (T : IncrementTree) (x : ℤ) : T.contourLabels x ≠ [] := by
  cases T <;> simp [contourLabels]

private lemma contourLabels_dropLast_append (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).dropLast ++ [x] = T.contourLabels x := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
    rw [contourLabels_node']
    have hs : (contourLabels s x) ≠ [] := contourLabels_ne_nil s x
    have htail : (contourLabels t (x + ε) ++ contourLabels s x) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hs
    rw [List.dropLast_cons_of_ne_nil htail, List.dropLast_append_of_ne_nil hs,
      List.cons_append, List.append_assoc, ihs]

private lemma contourLabels_dropLast_append_cons (T : IncrementTree) (x : ℤ) (rest : List ℤ) :
    (T.contourLabels x).dropLast ++ (x :: rest) = T.contourLabels x ++ rest := by
  calc
    (T.contourLabels x).dropLast ++ (x :: rest)
        = (T.contourLabels x).dropLast ++ ([x] ++ rest) := rfl
    _ = ((T.contourLabels x).dropLast ++ [x]) ++ rest := (List.append_assoc _ _ _).symm
    _ = T.contourLabels x ++ rest := by rw [contourLabels_dropLast_append]

private lemma take_contourLabels_aux (l : List SpineStep) (P Q : IncrementTree) (x : ℤ) :
    ((assemble l (join P Q)).contourLabels x).take
        ((l.map fun a => 2 * a.before.numNodes + 1).sum + 2 * P.numNodes + 1) =
      exploredLabels l x ++ P.contourLabels (x + (l.map fun a => (a.incr : ℤ)).sum) := by
  induction l generalizing x with
  | nil =>
    simp only [assemble, List.map_nil, List.sum_nil, exploredLabels, add_zero]
    rw [contourLabels_join]
    have hQexists : ∃ rest : List ℤ, contourLabels Q x = x :: rest := by
      cases Q with
      | nil => exact ⟨[], by simp [contourLabels]⟩
      | node δ q1 q2 => exact ⟨contourLabels q1 (x + δ) ++ contourLabels q2 x, rfl⟩
    rcases hQexists with ⟨rest, hQ⟩
    rw [hQ, contourLabels_dropLast_append_cons]
    simp only [Nat.zero_add, List.nil_append]
    rw [← length_contourLabels P x]
    exact List.take_left
  | cons a l ih =>
    rw [assemble, contourLabels_join, contourLabels_node']
    have hcontour : (a.before.contourLabels x).dropLast ++
        (x :: (contourLabels (assemble l (join P Q)) (x + a.incr) ++
          a.after.contourLabels x)) =
        a.before.contourLabels x ++
          (contourLabels (assemble l (join P Q)) (x + a.incr) ++ a.after.contourLabels x) :=
      contourLabels_dropLast_append_cons a.before x _
    rw [hcontour]
    have hsum : ((a :: l).map fun b => 2 * b.before.numNodes + 1).sum =
        (2 * a.before.numNodes + 1) +
          (l.map fun b => 2 * b.before.numNodes + 1).sum := by
      simp
    rw [hsum]
    set S : ℕ := (l.map fun b => 2 * b.before.numNodes + 1).sum + (2 * P.numNodes + 1) with hS
    have hidx : (2 * a.before.numNodes + 1) +
        (l.map fun b => 2 * b.before.numNodes + 1).sum + 2 * P.numNodes + 1 =
          (2 * a.before.numNodes + 1) + S := by
      rw [hS]
      omega
    rw [hidx]
    have hlen : (a.before.contourLabels x).length = 2 * a.before.numNodes + 1 :=
      length_contourLabels a.before x
    rw [← hlen]
    rw [List.take_append]
    rw [List.take_of_length_le (by omega : (a.before.contourLabels x).length ≤
      (a.before.contourLabels x).length + S)]
    have hsub : (a.before.contourLabels x).length + S - (a.before.contourLabels x).length = S := by
      omega
    rw [hsub]
    have hlenC : (contourLabels (assemble l (join P Q)) (x + a.incr)).length =
        2 * (assemble l (join P Q)).numNodes + 1 := length_contourLabels _ _
    have hle : S ≤ (contourLabels (assemble l (join P Q)) (x + a.incr)).length := by
      rw [hlenC, hS]
      have ht : (l.map fun b => 2 * b.before.numNodes + 1).sum + 2 * P.numNodes ≤
          2 * (assemble l (join P Q)).numNodes := by
        simpa [Corner.tree, Corner.time] using time_le_aux (Corner.mk l P Q)
      omega
    rw [List.take_append_of_le_length hle]
    have hSleft : S = (l.map fun b => 2 * b.before.numNodes + 1).sum + 2 * P.numNodes + 1 := by
      rw [hS]
      omega
    rw [hSleft, ih (x + a.incr)]
    simp [exploredLabels, List.map_cons, List.sum_cons, List.append_assoc, add_assoc]

/-- A tree has exactly one corner at each time of its contour. -/
theorem existsUnique_corner (T : IncrementTree) (k : ℕ) (hk : k ≤ 2 * T.numNodes) :
    ∃! c : Corner, c.tree = T ∧ c.time = k := by
  refine ⟨cornerAt T k, cornerAt_spec T k hk, ?_⟩
  intro c hc
  have h := corner_eq_cornerAt T c hc.1
  rwa [hc.2] at h

/-- The time of a corner is at most twice the number of edges of its tree. -/
theorem Corner.time_le (c : Corner) : c.time ≤ 2 * c.tree.numNodes :=
  time_le_aux c

/-- The labels read before the time of the corner. -/
theorem Corner.take_contourLabels (c : Corner) (x : ℤ) :
    (c.tree.contourLabels x).take (c.time + 1) =
      exploredLabels c.line x ++
        c.before.contourLabels (x + (c.line.map fun a => (a.incr : ℤ)).sum) := by
  rcases c with ⟨line, before, after⟩
  simpa [Corner.tree, Corner.time] using take_contourLabels_aux line before after x

private abbrev ExploredPart : Type := List (IncrementTree × SignType) × IncrementTree

private def listOfLengthEquiv (k : ℕ) :
    {L : List IncrementTree // L.length = k} ≃ (Fin k → IncrementTree) where
  toFun L i := L.1.get ⟨i.1, by rw [L.2]; exact i.2⟩
  invFun F := ⟨List.ofFn F, List.length_ofFn⟩
  left_inv L := by
    rcases L with ⟨L, hL⟩
    subst hL
    simp
  right_inv F := by
    funext i
    simp

private def afterList (l : List SpineStep) (Q : IncrementTree) : List IncrementTree :=
  l.map (fun a => a.after) ++ [Q]

private lemma afterList_cons (a : SpineStep) (l : List SpineStep) (Q : IncrementTree) :
    afterList (a :: l) Q = a.after :: afterList l Q := rfl

private def cornerOfList : List (IncrementTree × SignType) → IncrementTree →
    List IncrementTree → Corner
  | [], P, [] => ⟨[], P, .nil⟩
  | [], P, Q :: _ => ⟨[], P, Q⟩
  | _ :: _, P, [] => ⟨[], P, .nil⟩
  | q :: qs, P, A :: As =>
      let c := cornerOfList qs P As
      ⟨⟨q.1, q.2, A⟩ :: c.line, c.before, c.after⟩

private lemma explored_cornerOfList (qlist : List (IncrementTree × SignType))
    (P : IncrementTree) (L : List IncrementTree) (h : L.length = qlist.length + 1) :
    (cornerOfList qlist P L).explored = (qlist, P) := by
  induction qlist generalizing P L with
  | nil =>
    cases L with
    | nil => simp at h
    | cons Q rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => simp at h
  | cons q qs ih =>
    rcases q with ⟨b, δ⟩
    cases L with
    | nil => simp at h
    | cons A As =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [cornerOfList, Corner.explored, List.map_cons]
      change ((b, δ) :: (cornerOfList qs P As).explored.1,
        (cornerOfList qs P As).explored.2) = ((b, δ) :: qs, P)
      rw [ih P As h]

private lemma afterList_cornerOfList (qlist : List (IncrementTree × SignType))
    (P : IncrementTree) (L : List IncrementTree) (h : L.length = qlist.length + 1) :
    afterList (cornerOfList qlist P L).line (cornerOfList qlist P L).after = L := by
  induction qlist generalizing P L with
  | nil =>
    cases L with
    | nil => simp at h
    | cons Q rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => simp at h
  | cons q qs ih =>
    cases L with
    | nil => simp at h
    | cons A As =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [cornerOfList, afterList_cons]
      rw [ih P As h]

private lemma cornerOfList_afterList (line : List SpineStep) (P Q : IncrementTree) :
    cornerOfList (line.map fun a => (a.before, a.incr)) P (afterList line Q) = ⟨line, P, Q⟩ := by
  induction line with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨b, δ, aft⟩
    simp only [List.map_cons, afterList_cons, cornerOfList]
    rw [ih]

private abbrev ConfigPair : Type :=
  ↥{x : ExploredPart × List IncrementTree | x.2.length = x.1.1.length + 1}

private noncomputable def cornerEquivPair : Corner ≃ ConfigPair where
  toFun c := ⟨(c.explored, afterList c.line c.after), by
    simp [Corner.explored, afterList]⟩
  invFun x := cornerOfList x.1.1.1 x.1.1.2 x.1.2
  left_inv c := by
    rcases c with ⟨line, P, Q⟩
    simp only [Corner.explored]
    exact cornerOfList_afterList line P Q
  right_inv x := by
    rcases x with ⟨⟨⟨qlist, P⟩, L⟩, hL⟩
    apply Subtype.ext
    apply Prod.ext
    · exact explored_cornerOfList qlist P L hL
    · exact afterList_cornerOfList qlist P L hL

private def exploredSize (p : ExploredPart) : ℕ :=
  (p.1.map fun q => q.1.numNodes + 1).sum + p.2.numNodes

private def exploredTime (p : ExploredPart) : ℕ :=
  (p.1.map fun q => 2 * q.1.numNodes + 1).sum + 2 * p.2.numNodes

private noncomputable def exploredFactor (p : ExploredPart) : ℝ≥0∞ :=
  2 * p.2.weight * (p.1.map fun q => 3⁻¹ * q.1.weight).prod

private lemma time_eq_exploredTime (c : Corner) : c.time = exploredTime c.explored := by
  rcases c with ⟨l, P, Q⟩
  simp [Corner.time, Corner.explored, exploredTime, List.map_map, Function.comp_def]

private lemma exploredTime_add_length (p : ExploredPart) :
    exploredTime p + p.1.length = 2 * exploredSize p := by
  rcases p with ⟨l, P⟩
  induction l with
  | nil => simp [exploredTime, exploredSize]
  | cons q l ih =>
    simp only [exploredTime, exploredSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private lemma sum_explored_add_after (l : List SpineStep) :
    (l.map fun a => a.before.numNodes + 1).sum +
        (l.map fun a => a.after.numNodes).sum =
      (l.map fun a => a.before.numNodes + a.after.numNodes + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma sum_numNodes_afterList (l : List SpineStep) (Q : IncrementTree) :
    ((afterList l Q).map fun T => T.numNodes).sum =
      (l.map fun a => a.after.numNodes).sum + Q.numNodes := by
  simp [afterList, List.map_append, List.map_map, Function.comp_def]

private lemma prod_weight_afterList (l : List SpineStep) (Q : IncrementTree) :
    ((afterList l Q).map fun T => T.weight).prod =
      (l.map fun a => a.after.weight).prod * Q.weight := by
  simp [afterList, List.map_append, List.map_map, Function.comp_def]

private lemma tree_numNodes_eq (c : Corner) :
    c.tree.numNodes = exploredSize c.explored +
      ((afterList c.line c.after).map fun T => T.numNodes).sum := by
  rcases c with ⟨l, P, Q⟩
  rw [Corner.tree, numNodes_join_assemble]
  simp only [Corner.explored, exploredSize, List.map_map, Function.comp_def]
  rw [sum_numNodes_afterList]
  have h := sum_explored_add_after l
  omega

private lemma tree_weight_eq (c : Corner) :
    c.tree.weight = exploredFactor c.explored *
      ((afterList c.line c.after).map fun T => T.weight).prod := by
  rcases c with ⟨l, P, Q⟩
  rw [Corner.tree, weight_assemble, weight_join]
  simp only [Corner.explored, exploredFactor, List.map_map, Function.comp_def]
  rw [prod_weight_afterList]
  have hmap : l.map (fun a : SpineStep => 3⁻¹ * (a.before.weight * a.after.weight)) =
      l.map (fun a : SpineStep => (3⁻¹ * a.before.weight) * a.after.weight) := by
    apply List.map_congr_left
    intro a _
    rw [mul_assoc]
  rw [hmap, List.prod_map_mul]
  ac_rfl

private lemma time_cornerOfList (qlist : List (IncrementTree × SignType))
    (P : IncrementTree) (L : List IncrementTree) (h : L.length = qlist.length + 1) :
    (cornerOfList qlist P L).time = exploredTime (qlist, P) := by
  rw [time_eq_exploredTime, explored_cornerOfList qlist P L h]

private lemma tree_numNodes_cornerOfList (qlist : List (IncrementTree × SignType))
    (P : IncrementTree) (L : List IncrementTree) (h : L.length = qlist.length + 1) :
    (cornerOfList qlist P L).tree.numNodes =
      exploredSize (qlist, P) + (L.map fun T => T.numNodes).sum := by
  rw [tree_numNodes_eq, explored_cornerOfList qlist P L h, afterList_cornerOfList qlist P L h]

private lemma tree_weight_cornerOfList (qlist : List (IncrementTree × SignType))
    (P : IncrementTree) (L : List IncrementTree) (h : L.length = qlist.length + 1) :
    (cornerOfList qlist P L).tree.weight =
      exploredFactor (qlist, P) * (L.map fun T => T.weight).prod := by
  rw [tree_weight_eq, explored_cornerOfList qlist P L h, afterList_cornerOfList qlist P L h]

private def incrementTreeEquiv :
    IncrementTree ≃ Unit ⊕ (SignType × IncrementTree × IncrementTree) where
  toFun
    | .nil => Sum.inl ()
    | .node ε t s => Sum.inr (ε, t, s)
  invFun
    | Sum.inl () => .nil
    | Sum.inr (ε, t, s) => .node ε t s
  left_inv T := by cases T <;> rfl
  right_inv x := by rcases x with (⟨⟩ | ⟨ε, t, s⟩) <;> rfl

private lemma tsum_incrementTree (F : IncrementTree → ℝ≥0∞) :
    ∑' T : IncrementTree, F T =
      F .nil + ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree, F (.node ε t s) := by
  have h1 : ∑' T : IncrementTree, F T =
      ∑' x : Unit ⊕ (SignType × IncrementTree × IncrementTree), F (incrementTreeEquiv.symm x) := by
    rw [← Equiv.tsum_eq incrementTreeEquiv.symm F]
  rw [h1]
  let G : Unit ⊕ (SignType × IncrementTree × IncrementTree) → ℝ≥0∞ :=
    fun x => F (incrementTreeEquiv.symm x)
  have hleft : HasSum (G ∘ Sum.inl) (F (incrementTreeEquiv.symm (Sum.inl ()))) := by
    have h := ENNReal.summable.hasSum (f := G ∘ Sum.inl)
    simpa [tsum_eq_single () (fun _ h => absurd rfl h)] using h
  have hright : HasSum (G ∘ Sum.inr)
      (∑' x : SignType × IncrementTree × IncrementTree, G (Sum.inr x)) :=
    ENNReal.summable.hasSum
  have hsum : HasSum G
      (F (incrementTreeEquiv.symm (Sum.inl ())) +
        ∑' x : SignType × IncrementTree × IncrementTree, G (Sum.inr x)) :=
    hleft.sum hright
  have h2 : ∑' x : Unit ⊕ (SignType × IncrementTree × IncrementTree),
      F (incrementTreeEquiv.symm x) =
      F (incrementTreeEquiv.symm (Sum.inl ())) +
        ∑' x : SignType × IncrementTree × IncrementTree, G (Sum.inr x) := hsum.tsum_eq
  rw [h2]
  simp only [incrementTreeEquiv]
  congr 1
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro ε
  rw [ENNReal.tsum_prod']
  rfl

private abbrev finConsTreeEquiv (k : ℕ) :
    IncrementTree × (Fin k → IncrementTree) ≃ (Fin (k + 1) → IncrementTree) :=
  Fin.consEquiv (fun _ : Fin (k + 1) => IncrementTree)

private lemma prod_weight_finConsTree (k : ℕ) (t : IncrementTree) (rest : Fin k → IncrementTree) :
    ∏ i, ((finConsTreeEquiv k (t, rest)) i).weight =
      t.weight * ∏ i, (rest i).weight := by
  simp [finConsTreeEquiv, Fin.consEquiv, Fin.prod_univ_succ]

private lemma tsum_pi_prod_weight (k : ℕ) :
    ∑' F : Fin k → IncrementTree, ∏ i, (F i).weight = 1 := by
  induction k with
  | zero =>
    rw [tsum_fintype]
    simp
  | succ k ih =>
    rw [← (finConsTreeEquiv k).tsum_eq
      (fun F : Fin (k + 1) → IncrementTree => ∏ i, (F i).weight)]
    rw [ENNReal.tsum_prod']
    have hinner : ∀ t : IncrementTree,
        ∑' rest : Fin k → IncrementTree,
          ∏ i, ((finConsTreeEquiv k (t, rest)) i).weight = t.weight * 1 := by
      intro t
      simp_rw [prod_weight_finConsTree]
      rw [ENNReal.tsum_mul_left, ih, mul_one]
    rw [tsum_congr hinner]
    simpa using tsum_weight

private lemma tsum_configPair (H : ExploredPart → List IncrementTree → ℝ≥0∞) :
    ∑' x : ConfigPair, H x.1.1 x.1.2 =
      ∑' p : ExploredPart, ∑' F : Fin (p.1.length + 1) → IncrementTree,
        H p (List.ofFn F) := by
  calc
    ∑' x : ConfigPair, H x.1.1 x.1.2
        = ∑' x : ExploredPart × List IncrementTree,
            (if x.2.length = x.1.1.length + 1 then H x.1 x.2 else 0) := by
          rw [tsum_subtype {x : ExploredPart × List IncrementTree |
                x.2.length = x.1.1.length + 1} (fun x => H x.1 x.2)]
          simp [Set.indicator]
    _ = ∑' p : ExploredPart, ∑' F : Fin (p.1.length + 1) → IncrementTree,
          H p (List.ofFn F) := by
          rw [ENNReal.tsum_prod']
          apply tsum_congr
          intro p
          change ∑' L : List IncrementTree,
            (if L.length = p.1.length + 1 then H p L else 0) = _
          have hsub : ∑' L : ↥{L : List IncrementTree | L.length = p.1.length + 1}, H p L.1 =
              ∑' L : List IncrementTree,
                (if L.length = p.1.length + 1 then H p L else 0) := by
            simpa [Set.indicator] using
              (tsum_subtype {L : List IncrementTree | L.length = p.1.length + 1}
                (fun L => H p L))
          rw [← hsub]
          rw [← (listOfLengthEquiv (p.1.length + 1)).tsum_eq
            (fun F : Fin (p.1.length + 1) → IncrementTree => H p (List.ofFn F))]
          apply tsum_congr
          intro L
          have hval : List.ofFn (listOfLengthEquiv (p.1.length + 1) L) = L.1 :=
            congrArg Subtype.val ((listOfLengthEquiv (p.1.length + 1)).left_inv L)
          rw [hval]

private lemma sum_numNodes_ofFn (k : ℕ) (F : Fin k → IncrementTree) :
    ((List.ofFn F).map fun T => T.numNodes).sum = forestSize F := by
  simp [forestSize, List.map_ofFn, List.sum_ofFn, Function.comp_def]

private lemma prod_weight_ofFn (k : ℕ) (F : Fin k → IncrementTree) :
    ((List.ofFn F).map fun T => T.weight).prod = ∏ i, (F i).weight := by
  simp [List.map_ofFn, List.prod_ofFn, Function.comp_def]

private lemma G_eq_zero_of_lt (N : ℕ) (G : ExploredPart → ℝ≥0∞)
    (hG : ∀ c : Corner, N < c.time → G c.explored = 0)
    (p : ExploredPart) (hp : N < exploredTime p) : G p = 0 := by
  let L : List IncrementTree := List.replicate (p.1.length + 1) .nil
  have hL : L.length = p.1.length + 1 := by simp [L]
  let c : Corner := cornerOfList p.1 p.2 L
  have hce : c.explored = p := explored_cornerOfList p.1 p.2 L hL
  have hct : c.time = exploredTime p := time_cornerOfList p.1 p.2 L hL
  have h0 : G c.explored = 0 := hG c (by rw [hct]; exact hp)
  rwa [hce] at h0

private lemma inner_sum_le (n N : ℕ) (hN : N ≤ 2 * n)
    (G : ExploredPart → ℝ≥0∞)
    (hG : ∀ c : Corner, N < c.time → G c.explored = 0)
    (p : ExploredPart) :
    ∑' F : Fin (p.1.length + 1) → IncrementTree,
      (if exploredSize p + forestSize F = n then
        exploredFactor p * (∏ i, (F i).weight) * G p else 0) ≤
    ENNReal.ofReal (2 / (2 * n + 1 - N)) *
      ∑' F : Fin (p.1.length + 1) → IncrementTree,
        exploredFactor p * (∏ i, (F i).weight) * G p := by
  let k := p.1.length + 1
  let A := exploredFactor p
  let t := exploredTime p
  let e := exploredSize p
  by_cases hNp : N < t
  · have hGp : G p = 0 := G_eq_zero_of_lt N G hG p hNp
    have hleft : (∑' F : Fin k → IncrementTree,
        (if e + forestSize F = n then A * (∏ i, (F i).weight) * G p else 0)) = 0 := by
      apply ENNReal.tsum_eq_zero.2
      intro F
      simp [hGp]
    have hright : (∑' F : Fin k → IncrementTree,
        A * (∏ i, (F i).weight) * G p) = 0 := by
      simp [hGp]
    rw [hleft, hright, mul_zero]
  · have htN : t ≤ N := le_of_not_gt hNp
    by_cases he : e ≤ n
    · let s := n - e
      have hterm : ∀ F : Fin k → IncrementTree,
          (if e + forestSize F = n then A * (∏ i, (F i).weight) * G p else 0)
          = A * G p * (if forestSize F = s then (∏ i, (F i).weight) else 0) := by
        intro F
        by_cases hfs : forestSize F = s
        · have hcond : e + forestSize F = n := by omega
          rw [ite_eq_left hcond, ite_eq_left hfs]
          ac_rfl
        · have hcond : ¬ e + forestSize F = n := by omega
          rw [ite_eq_right hcond, ite_eq_right hfs, mul_zero]
      have hleft_eq : (∑' F : Fin k → IncrementTree,
          (if e + forestSize F = n then A * (∏ i, (F i).weight) * G p else 0))
          = A * G p * (∑' F : Fin k → IncrementTree,
              (if forestSize F = s then (∏ i, (F i).weight) else 0)) := by
        simp_rw [hterm, ENNReal.tsum_mul_left]
      have hk : 0 < k := by simp [k]
      have hbound := tsum_forest_size_le k s hk
      have hden : 2 * (s : ℝ) + (k : ℝ) = 2 * (n : ℝ) + 1 - (t : ℝ) := by
        have htpR : (t : ℝ) + (p.1.length : ℝ) = 2 * (e : ℝ) := by
          exact_mod_cast exploredTime_add_length p
        have hne : n = s + e := by simp [s]; omega
        have hneR : (n : ℝ) = (s : ℝ) + (e : ℝ) := by exact_mod_cast hne
        have hkR : (k : ℝ) = (p.1.length : ℝ) + 1 := by
          exact_mod_cast (by simp [k] : k = p.1.length + 1)
        linarith
      have hbound' : (∑' F : Fin k → IncrementTree,
            (if forestSize F = s then (∏ i, (F i).weight) else 0))
          ≤ ENNReal.ofReal (2 / (2 * n + 1 - t)) := by
        simpa [hden] using hbound
      have hfrac : (2 : ℝ) / (2 * (n : ℝ) + 1 - (t : ℝ)) ≤
          2 / (2 * (n : ℝ) + 1 - (N : ℝ)) := by
        have hN_R : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hN
        have htN_R : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast htN
        have hposN : 0 < 2 * (n : ℝ) + 1 - (N : ℝ) := by linarith
        have hle : 2 * (n : ℝ) + 1 - (N : ℝ) ≤ 2 * (n : ℝ) + 1 - (t : ℝ) := by linarith
        exact div_le_div_of_nonneg_left (by norm_num) hposN hle
      have hbound2 : (∑' F : Fin k → IncrementTree,
            (if forestSize F = s then (∏ i, (F i).weight) else 0))
          ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) :=
        le_trans hbound' (ENNReal.ofReal_le_ofReal hfrac)
      have hright_sum : (∑' F : Fin k → IncrementTree,
          A * (∏ i, (F i).weight) * G p) = A * G p := by
        calc
          ∑' F : Fin k → IncrementTree, A * (∏ i, (F i).weight) * G p
              = ∑' F : Fin k → IncrementTree,
                  (A * G p) * (∏ i, (F i).weight) := by
                    apply tsum_congr
                    intro F
                    ac_rfl
          _ = (A * G p) * ∑' F : Fin k → IncrementTree, ∏ i, (F i).weight := by
                    rw [ENNReal.tsum_mul_left]
          _ = (A * G p) * 1 := by rw [tsum_pi_prod_weight]
          _ = A * G p := by rw [mul_one]
      calc
        ∑' F : Fin k → IncrementTree,
            (if e + forestSize F = n then A * (∏ i, (F i).weight) * G p else 0)
            = A * G p * (∑' F : Fin k → IncrementTree,
                (if forestSize F = s then (∏ i, (F i).weight) else 0)) := hleft_eq
        _ ≤ A * G p * ENNReal.ofReal (2 / (2 * n + 1 - N)) :=
              mul_le_mul_right hbound2 (A * G p)
        _ = ENNReal.ofReal (2 / (2 * n + 1 - N)) *
              (∑' F : Fin k → IncrementTree,
                A * (∏ i, (F i).weight) * G p) := by
              rw [hright_sum, mul_comm]
    · have hleft : (∑' F : Fin k → IncrementTree,
          (if e + forestSize F = n then A * (∏ i, (F i).weight) * G p else 0)) = 0 := by
        apply ENNReal.tsum_eq_zero.2
        intro F
        have hcond : ¬ e + forestSize F = n := by omega
        simp [hcond]
      rw [hleft]
      exact zero_le

/-- **Prefix transfer.** For a function of the explored part that vanishes at the corners of time
larger than `N`, the sum over the trees with `n` edges and their corners is at most `2 / (2 n + 1 -
N)` times the sum over all trees. -/
theorem tsum_corner_numNodes_eq_le (n N : ℕ) (hN : N ≤ 2 * n)
    (G : List (IncrementTree × SignType) × IncrementTree → ℝ≥0∞)
    (hG : ∀ c : Corner, N < c.time → G c.explored = 0) :
    ∑' c : Corner, (if c.tree.numNodes = n then c.tree.weight * G c.explored else 0) ≤
      ENNReal.ofReal (2 / (2 * n + 1 - N)) * ∑' c : Corner, c.tree.weight * G c.explored := by
  let C : ℝ≥0∞ := ENNReal.ofReal (2 / (2 * n + 1 - N))
  -- Build the two sums over configurations.
  let H_L : ExploredPart → List IncrementTree → ℝ≥0∞ := fun p L =>
    if exploredSize p + (L.map fun T => T.numNodes).sum = n then
      exploredFactor p * (L.map fun T => T.weight).prod * G p else 0
  let H_R : ExploredPart → List IncrementTree → ℝ≥0∞ := fun p L =>
    exploredFactor p * (L.map fun T => T.weight).prod * G p
  have hLidx :
      (∑' c : Corner,
        (if c.tree.numNodes = n then c.tree.weight * G c.explored else 0))
      = ∑' p : ExploredPart, ∑' F : Fin (p.1.length + 1) → IncrementTree,
          (if exploredSize p + forestSize F = n then
            exploredFactor p * (∏ i, (F i).weight) * G p else 0) := by
    rw [← (cornerEquivPair.symm).tsum_eq (fun c : Corner =>
      (if c.tree.numNodes = n then c.tree.weight * G c.explored else 0))]
    have hpoint : (∑' x : ConfigPair,
        (if (cornerEquivPair.symm x).tree.numNodes = n then
          (cornerEquivPair.symm x).tree.weight * G (cornerEquivPair.symm x).explored else 0))
        = ∑' x : ConfigPair, H_L x.1.1 x.1.2 := by
      apply tsum_congr
      intro x
      rcases x with ⟨⟨⟨qlist, P⟩, L⟩, hL⟩
      change (if (cornerOfList qlist P L).tree.numNodes = n then
          (cornerOfList qlist P L).tree.weight * G (cornerOfList qlist P L).explored else 0)
        = (if exploredSize (qlist, P) + (L.map fun T => T.numNodes).sum = n then
            exploredFactor (qlist, P) * (L.map fun T => T.weight).prod * G (qlist, P) else 0)
      rw [tree_numNodes_cornerOfList qlist P L hL,
        tree_weight_cornerOfList qlist P L hL,
        explored_cornerOfList qlist P L hL]
    rw [hpoint, tsum_configPair H_L]
    apply tsum_congr
    intro p
    apply tsum_congr
    intro F
    dsimp only [H_L]
    simp only [sum_numNodes_ofFn, prod_weight_ofFn]
  have hRidx :
      (∑' c : Corner, c.tree.weight * G c.explored)
      = ∑' p : ExploredPart, ∑' F : Fin (p.1.length + 1) → IncrementTree,
          exploredFactor p * (∏ i, (F i).weight) * G p := by
    rw [← (cornerEquivPair.symm).tsum_eq (fun c : Corner => c.tree.weight * G c.explored)]
    have hpoint : (∑' x : ConfigPair,
        (cornerEquivPair.symm x).tree.weight * G (cornerEquivPair.symm x).explored)
        = ∑' x : ConfigPair, H_R x.1.1 x.1.2 := by
      apply tsum_congr
      intro x
      rcases x with ⟨⟨⟨qlist, P⟩, L⟩, hL⟩
      change (cornerOfList qlist P L).tree.weight * G (cornerOfList qlist P L).explored
        = exploredFactor (qlist, P) * (L.map fun T => T.weight).prod * G (qlist, P)
      rw [tree_weight_cornerOfList qlist P L hL,
        explored_cornerOfList qlist P L hL]
    rw [hpoint, tsum_configPair H_R]
    apply tsum_congr
    intro p
    apply tsum_congr
    intro F
    dsimp only [H_R]
    simp only [prod_weight_ofFn]
  rw [hLidx, hRidx]
  calc
    ∑' p : ExploredPart, ∑' F : Fin (p.1.length + 1) → IncrementTree,
        (if exploredSize p + forestSize F = n then
          exploredFactor p * (∏ i, (F i).weight) * G p else 0)
        ≤ ∑' p : ExploredPart, C * (∑' F : Fin (p.1.length + 1) → IncrementTree,
            exploredFactor p * (∏ i, (F i).weight) * G p) := by
          apply ENNReal.tsum_le_tsum
          intro p
          exact inner_sum_le n N hN G hG p
    _ = C * ∑' p : ExploredPart, ∑' F : Fin (p.1.length + 1) → IncrementTree,
          exploredFactor p * (∏ i, (F i).weight) * G p := by
          rw [ENNReal.tsum_mul_left]

private lemma tsum_corner_by_tree (F : Corner → ℝ≥0∞) :
    ∑' c : Corner, F c =
      ∑' T : IncrementTree, ∑' c : {c : Corner // c.tree = T}, F c.1 := by
  let e := Equiv.sigmaFiberEquiv (Corner.tree)
  calc
    ∑' c : Corner, F c
        = ∑' x : (T : IncrementTree) × {c : Corner // c.tree = T}, F (e x) := by
          rw [← e.tsum_eq F]
    _ = ∑' T : IncrementTree, ∑' c : {c : Corner // c.tree = T}, F c.1 := by
          calc
            ∑' x : (T : IncrementTree) × {c : Corner // c.tree = T}, F (e x)
                = ∑' x : (T : IncrementTree) × {c : Corner // c.tree = T}, F x.2.1 := by
                  apply tsum_congr
                  intro x
                  rw [Equiv.sigmaFiberEquiv_apply]
            _ = ∑' T : IncrementTree, ∑' c : {c : Corner // c.tree = T}, F c.1 :=
                  ENNReal.tsum_sigma (fun (T : IncrementTree)
                    (c : {c : Corner // c.tree = T}) => F c.1)

open scoped Classical in
private lemma tsum_corner_fiber_indicator (S : Set ExploredPart)
    (huniq : ∀ c c' : Corner, c.tree = c'.tree → c.explored ∈ S → c'.explored ∈ S → c = c')
    (w : IncrementTree → ℝ≥0∞) (T : IncrementTree) :
    ∑' c : {c : Corner // c.tree = T},
      (if c.1.explored ∈ S then w T else 0) =
      if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S then w T else 0 := by
  classical
  by_cases hex : ∃ c : Corner, c.tree = T ∧ c.explored ∈ S
  · rcases hex with ⟨c0, hc0T, hc0S⟩
    rw [ite_eq_left (show ∃ c : Corner, c.tree = T ∧ c.explored ∈ S from ⟨c0, hc0T, hc0S⟩)]
    rw [tsum_eq_single ⟨c0, hc0T⟩]
    · simp [hc0S]
    · intro x hx
      have hxS : x.1.explored ∉ S := by
        intro hxS
        have heq : x.1 = c0 := huniq x.1 c0 (by rw [x.2, hc0T]) hxS hc0S
        apply hx
        apply Subtype.ext
        exact heq
      simp [hxS]
  · rw [ite_eq_right hex]
    apply ENNReal.tsum_eq_zero.2
    intro x
    have hxS : x.1.explored ∉ S := fun hxS => hex ⟨x.1, x.2, hxS⟩
    simp [hxS]

open scoped Classical in
/-- The weight of the trees with `n` edges that have a corner whose explored part is in `S` is at
most `2 / (2 n + 1 - N)` times the weight of all such trees, if these corners have time at most `N`
and each tree has at most one of them. -/
theorem tsum_exists_corner_le (n N : ℕ) (hN : N ≤ 2 * n)
    (S : Set (List (IncrementTree × SignType) × IncrementTree))
    (hS : ∀ c : Corner, c.explored ∈ S → c.time ≤ N)
    (huniq : ∀ c c' : Corner, c.tree = c'.tree → c.explored ∈ S → c'.explored ∈ S → c = c') :
    ∑' T : IncrementTree,
        (if T.numNodes = n ∧ ∃ c : Corner, c.tree = T ∧ c.explored ∈ S then T.weight else 0) ≤
      ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        ∑' T : IncrementTree,
          if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S then T.weight else 0 := by
  let G : List (IncrementTree × SignType) × IncrementTree → ℝ≥0∞ :=
    fun p => if p ∈ S then 1 else 0
  have hG : ∀ c : Corner, N < c.time → G c.explored = 0 := by
    intro c hc
    have hnot : c.explored ∉ S := by
      intro hmem
      have := hS c hmem
      omega
    simp [G, hnot]
  have hLtree :
      (∑' T : IncrementTree,
        (if T.numNodes = n ∧ ∃ c : Corner, c.tree = T ∧ c.explored ∈ S then T.weight else 0))
      = ∑' c : Corner, (if c.tree.numNodes = n then c.tree.weight * G c.explored else 0) := by
    rw [tsum_corner_by_tree (fun c =>
      (if c.tree.numNodes = n then c.tree.weight * G c.explored else 0))]
    apply tsum_congr
    intro T
    have hstep : (∑' c : {c : Corner // c.tree = T},
        (if c.1.tree.numNodes = n then c.1.tree.weight * G c.1.explored else 0))
        = ∑' c : {c : Corner // c.tree = T},
            (if c.1.explored ∈ S then (if T.numNodes = n then T.weight else 0) else 0) := by
      apply tsum_congr
      intro c
      rw [c.2]
      by_cases hT : T.numNodes = n <;> by_cases hmem : c.1.explored ∈ S <;>
        simp [G, hT, hmem]
    rw [hstep, tsum_corner_fiber_indicator S huniq
      (fun T => if T.numNodes = n then T.weight else 0) T]
    by_cases hT : T.numNodes = n <;> by_cases hex : ∃ c : Corner, c.tree = T ∧ c.explored ∈ S <;>
      simp [hT, hex]
  have hRtree :
      (∑' T : IncrementTree,
        if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S then T.weight else 0)
      = ∑' c : Corner, c.tree.weight * G c.explored := by
    rw [tsum_corner_by_tree (fun c => c.tree.weight * G c.explored)]
    apply tsum_congr
    intro T
    have hstep : (∑' c : {c : Corner // c.tree = T},
        c.1.tree.weight * G c.1.explored)
        = ∑' c : {c : Corner // c.tree = T},
            (if c.1.explored ∈ S then T.weight else 0) := by
      apply tsum_congr
      intro c
      rw [c.2]
      by_cases hmem : c.1.explored ∈ S <;> simp [G, hmem]
    rw [hstep, tsum_corner_fiber_indicator S huniq (fun T => T.weight) T]
  have hmain := tsum_corner_numNodes_eq_le n N hN G hG
  rw [← hLtree, ← hRtree] at hmain
  exact hmain

end BrownianMap.IncrementTree

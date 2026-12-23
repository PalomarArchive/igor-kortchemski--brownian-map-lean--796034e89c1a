/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Non-crossing walks

Two walks along non-crossing arcs on a line, whose vertex classes do not cross, from positions `a`
to `b` and from `c` to `d`, where `d ≤ b ≤ c ≤ a` are not strictly inside an arc, have a common
vertex.
-/

@[expose] public section

namespace BrownianMap

private noncomputable def chosenArc {ι V : Type*} {v : ι → V} {E : ι → ι → Prop}
    {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} (h : G.Adj x y) : ι × ι :=
  let h' := hG x y h
  let i := Classical.choose h'
  let j := Classical.choose (Classical.choose_spec h')
  (i, j)

private lemma chosenArc_E {ι V : Type*} {v : ι → V} {E : ι → ι → Prop}
    {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} (h : G.Adj x y) :
    E (chosenArc hG h).1 (chosenArc hG h).2 := by
  unfold chosenArc
  exact (Classical.choose_spec (Classical.choose_spec (hG x y h))).1

private lemma chosenArc_orientation {ι V : Type*} {v : ι → V} {E : ι → ι → Prop}
    {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} (h : G.Adj x y) :
    (v (chosenArc hG h).1 = x ∧ v (chosenArc hG h).2 = y) ∨
      (v (chosenArc hG h).1 = y ∧ v (chosenArc hG h).2 = x) := by
  unfold chosenArc
  exact (Classical.choose_spec (Classical.choose_spec (hG x y h))).2

private noncomputable def arcStart {ι V : Type*} {v : ι → V} {E : ι → ι → Prop}
    {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} (h : G.Adj x y) : ι := by
  classical
  exact if v (chosenArc hG h).1 = x then (chosenArc hG h).1 else (chosenArc hG h).2

private noncomputable def arcFinish {ι V : Type*} {v : ι → V} {E : ι → ι → Prop}
    {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} (h : G.Adj x y) : ι := by
  classical
  exact if v (chosenArc hG h).1 = x then (chosenArc hG h).2 else (chosenArc hG h).1

private lemma arcStart_vertex {ι V : Type*} {v : ι → V} {E : ι → ι → Prop}
    {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} (h : G.Adj x y) : v (arcStart hG h) = x := by
  classical
  unfold arcStart
  have hne : x ≠ y := G.ne_of_adj h
  rcases chosenArc_orientation hG h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1]
  · have h1' : v (chosenArc hG h).1 ≠ x := by rw [h1]; exact hne.symm
    simp [h1', h2]

private lemma arcFinish_vertex {ι V : Type*} {v : ι → V} {E : ι → ι → Prop}
    {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} (h : G.Adj x y) : v (arcFinish hG h) = y := by
  classical
  unfold arcFinish
  have hne : x ≠ y := G.ne_of_adj h
  rcases chosenArc_orientation hG h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · have hne' : y ≠ x := hne.symm
    simp [h1, hne']

private lemma arcStart_finish_eq {ι V : Type*} {v : ι → V} {E : ι → ι → Prop}
    {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} (h : G.Adj x y) :
    (arcStart hG h = (chosenArc hG h).1 ∧ arcFinish hG h = (chosenArc hG h).2) ∨
      (arcStart hG h = (chosenArc hG h).2 ∧ arcFinish hG h = (chosenArc hG h).1) := by
  unfold arcStart arcFinish
  by_cases h1 : v (chosenArc hG h).1 = x <;> simp [h1]

private def over {ι : Type*} [LinearOrder ι] (q x y : ι) : Bool :=
  if (x < q ∧ q < y) ∨ (y < q ∧ q < x) then true else false

private lemma over_comm {ι : Type*} [LinearOrder ι] (q x y : ι) :
    over q x y = over q y x := by
  unfold over
  by_cases h : (x < q ∧ q < y) ∨ (y < q ∧ q < x)
  · have h' : (y < q ∧ q < x) ∨ (x < q ∧ q < y) := h.symm
    simp [h, h']
  · have h' : ¬ ((y < q ∧ q < x) ∨ (x < q ∧ q < y)) := by
      rwa [or_comm]
    simp [h, h']

private lemma over_arcStart_finish {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} (h : G.Adj x y) (q : ι) :
    over q (arcStart hG h) (arcFinish hG h) =
      over q (chosenArc hG h).1 (chosenArc hG h).2 := by
  rcases arcStart_finish_eq hG h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, over_comm]

private def ind {ι : Type*} [LinearOrder ι] (q x : ι) : Bool :=
  if x < q then true else false

private lemma over_eq_ind_xor {ι : Type*} [LinearOrder ι] {q x y : ι}
    (hx : x ≠ q) (hy : y ≠ q) :
    over q x y = (ind q x ^^ ind q y) := by
  unfold over ind
  by_cases hA : x < q <;> by_cases hB : y < q
  · have hqx : ¬ q < x := not_lt_of_gt hA
    have hqy : ¬ q < y := not_lt_of_gt hB
    simp [hA, hB, hqx, hqy]
  · have hqy : q < y := lt_of_le_of_ne (le_of_not_gt hB) (Ne.symm hy)
    have hqx : ¬ q < x := not_lt_of_gt hA
    simp [hA, hB, hqy, hqx]
  · have hqx : q < x := lt_of_le_of_ne (le_of_not_gt hA) (Ne.symm hx)
    have hqy : ¬ q < y := not_lt_of_gt hB
    simp [hA, hB, hqx, hqy]
  · have hqx : q < x := lt_of_le_of_ne (le_of_not_gt hA) (Ne.symm hx)
    have hqy : q < y := lt_of_le_of_ne (le_of_not_gt hB) (Ne.symm hy)
    simp [hA, hB, hqx, hqy]

private lemma xor_chain4 (a b c d : Bool) :
    (((a ^^ b) ^^ (b ^^ c)) ^^ (c ^^ d)) = (a ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma over_eq_of_chain {ι : Type*} [LinearOrder ι] {q p i j p' : ι}
    (hp : p ≠ q) (hi : i ≠ q) (hj : j ≠ q) (hp' : p' ≠ q) :
    ((over q p i ^^ over q i j) ^^ over q j p') = over q p p' := by
  rw [over_eq_ind_xor hp hi, over_eq_ind_xor hi hj, over_eq_ind_xor hj hp',
    over_eq_ind_xor hp hp']
  exact xor_chain4 (ind q p) (ind q i) (ind q j) (ind q p')

private noncomputable def arcParity {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} : G.Walk x y → ι → Bool
  | .nil, _ => false
  | .cons h W, q =>
      let pa := chosenArc hG h
      over q pa.1 pa.2 ^^ arcParity hG W q

private noncomputable def classParity {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} (W : G.Walk x y) (p p' q : ι) : Bool :=
  match W with
  | .nil => over q p p'
  | .cons h W' =>
      over q p (arcStart hG h) ^^ classParity hG W' (arcFinish hG h) p' q

private lemma classParity_xor_arcParity {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {x y : V} (W : G.Walk x y) {p p' q : ι}
    (hp : v p = x) (hp' : v p' = y) (hq : v q ∉ W.support) :
    (classParity hG W p p' q ^^ arcParity hG W q) = over q p p' := by
  induction W generalizing p q with
  | nil => simp [classParity, arcParity]
  | cons h W' ih =>
      rename_i x y z
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hq
      obtain ⟨hqvx, hqvW⟩ := hq
      have hpx : v p = x := hp
      have hpy : v (arcFinish hG h) = y := arcFinish_vertex hG h
      have hsx : v (arcStart hG h) = x := arcStart_vertex hG h
      have ih' := ih (p := arcFinish hG h) (q := q) hpy hp' hqvW
      have hp_ne_q : p ≠ q := fun h => hqvx (by rw [← hpx, h])
      have hs_ne_q : arcStart hG h ≠ q := fun h => hqvx (by rw [← hsx, h])
      have hf_ne_q : arcFinish hG h ≠ q := by
        intro h
        have hyW : y ∈ W'.support := SimpleGraph.Walk.start_mem_support W'
        have hqy : v q = y := by rw [← h, hpy]
        exact hqvW (by rw [hqy]; exact hyW)
      have hp'_ne_q : p' ≠ q := by
        intro h
        have hzW : z ∈ W'.support := SimpleGraph.Walk.end_mem_support W'
        have hqz : v q = z := by rw [← h, hp']
        exact hqvW (by rw [hqz]; exact hzW)
      calc
        (classParity hG (SimpleGraph.Walk.cons h W') p p' q ^^
            arcParity hG (SimpleGraph.Walk.cons h W') q)
            = ((over q p (arcStart hG h) ^^
                (classParity hG W' (arcFinish hG h) p' q ^^ arcParity hG W' q)) ^^
                over q (chosenArc hG h).1 (chosenArc hG h).2) := by
              simp only [classParity, arcParity]
              simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
        _ = ((over q p (arcStart hG h) ^^ over q (arcFinish hG h) p') ^^
              over q (chosenArc hG h).1 (chosenArc hG h).2) := by
              rw [ih']
        _ = ((over q p (arcStart hG h) ^^
              over q (arcStart hG h) (arcFinish hG h)) ^^
              over q (arcFinish hG h) p') := by
              rw [over_arcStart_finish hG h q]
              simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
        _ = over q p p' := over_eq_of_chain hp_ne_q hs_ne_q hf_ne_q hp'_ne_q

private lemma alternating_of_between_not_between {ι : Type*} [LinearOrder ι]
    {p p' q1 q2 : ι}
    (h1 : (p < q1 ∧ q1 < p') ∨ (p' < q1 ∧ q1 < p))
    (h2 : ¬ ((p < q2 ∧ q2 < p') ∨ (p' < q2 ∧ q2 < p)))
    (hpq2 : p ≠ q2) (hp'q2 : p' ≠ q2) :
    (q2 < p ∧ p < q1 ∧ q1 < p') ∨ (p < q1 ∧ q1 < p' ∧ p' < q2) ∨
      (q2 < p' ∧ p' < q1 ∧ q1 < p) ∨ (p' < q1 ∧ q1 < p ∧ p < q2) := by
  rcases h1 with ⟨hpq1, hq1p'⟩ | ⟨hp'q1, hq1p⟩
  · rcases lt_or_gt_of_ne hpq2 with hpq2lt | hq2plt
    · rcases lt_or_gt_of_ne hp'q2 with hp'q2lt | hq2p'lt
      · exact Or.inr (Or.inl ⟨hpq1, hq1p', hp'q2lt⟩)
      · exfalso
        exact h2 (Or.inl ⟨hpq2lt, hq2p'lt⟩)
    · exact Or.inl ⟨hq2plt, hpq1, hq1p'⟩
  · rcases lt_or_gt_of_ne hpq2 with hpq2lt | hq2plt
    · exact Or.inr (Or.inr (Or.inr ⟨hp'q1, hq1p, hpq2lt⟩))
    · rcases lt_or_gt_of_ne hp'q2 with hp'q2lt | hq2p'lt
      · exfalso
        exact h2 (Or.inr ⟨hp'q2lt, hq2plt⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hq2p'lt, hp'q1, hq1p⟩))

private lemma false_of_between_not_between {ι V : Type*} [LinearOrder ι]
    {v : ι → V}
    (hv : ∀ i j k l, i < k → k < j → j < l → v i = v j → v k = v l → v i = v k)
    {p p' q1 q2 : ι} (hpp' : v p = v p') (hqq' : v q1 = v q2)
    (hne : v p ≠ v q1) (hpq2 : p ≠ q2) (hp'q2 : p' ≠ q2)
    (h1 : (p < q1 ∧ q1 < p') ∨ (p' < q1 ∧ q1 < p))
    (h2 : ¬ ((p < q2 ∧ q2 < p') ∨ (p' < q2 ∧ q2 < p))) : False := by
  have halt := alternating_of_between_not_between h1 h2 hpq2 hp'q2
  rcases halt with ⟨hq2p, hpq1, hq1p'⟩ | ⟨hpq1, hq1p', hp'q2⟩ |
    ⟨hq2p', hp'q1, hq1p⟩ | ⟨hp'q1, hq1p, hpq2⟩
  · have hvq := hv q2 q1 p p' hq2p hpq1 hq1p' hqq'.symm hpp'
    exact hne (by rw [← hvq, ← hqq'])
  · have hvq := hv p p' q1 q2 hpq1 hq1p' hp'q2 hpp' hqq'
    exact hne hvq
  · have hvq := hv q2 q1 p' p hq2p' hp'q1 hq1p hqq'.symm hpp'.symm
    exact hne (by rw [hpp', ← hvq, ← hqq'])
  · have hvq := hv p' p q1 q2 hp'q1 hq1p hpq2 hpp'.symm hqq'
    exact hne (by rw [hpp', hvq])

private lemma over_eq_of_eq_vertex {ι V : Type*} [LinearOrder ι] {v : ι → V}
    (hv : ∀ i j k l, i < k → k < j → j < l → v i = v j → v k = v l → v i = v k)
    {p p' q1 q2 : ι} (hpp' : v p = v p') (hqq' : v q1 = v q2)
    (hne : v p ≠ v q1) :
    over q1 p p' = over q2 p p' := by
  have hpq1 : p ≠ q1 := fun h => hne (by rw [h])
  have hp'q1 : p' ≠ q1 := fun h => hne (by rw [hpp', h])
  have hpq2 : p ≠ q2 := fun h => hne (by rw [h, ← hqq'])
  have hp'q2 : p' ≠ q2 := fun h => hne (by rw [hpp', h, ← hqq'])
  unfold over
  by_cases h1 : (p < q1 ∧ q1 < p') ∨ (p' < q1 ∧ q1 < p) <;>
    by_cases h2 : (p < q2 ∧ q2 < p') ∨ (p' < q2 ∧ q2 < p)
  · simp [h1, h2]
  · exfalso
    exact false_of_between_not_between hv hpp' hqq' hne hpq2 hp'q2 h1 h2
  · exfalso
    have hne2 : v p ≠ v q2 := fun h => hne (by rw [h, hqq'.symm])
    exact false_of_between_not_between hv hpp' hqq'.symm hne2 hpq1 hp'q1 h2 h1
  · simp [h1, h2]

private lemma over_eq_true_iff_lt {ι : Type*} [LinearOrder ι] {q i j : ι} (hij : i < j) :
    over q i j = true ↔ i < q ∧ q < j := by
  by_cases hqi : q = i
  · rw [hqi]
    unfold over
    simp
  · by_cases hqj : q = j
    · rw [hqj]
      unfold over
      simp
    · rw [over_eq_ind_xor (Ne.symm hqi) (Ne.symm hqj)]
      unfold ind
      by_cases hA : i < q <;> by_cases hB : q < j
      · have hji : ¬ j < q := not_lt_of_gt hB
        simp [hA, hB, hji]
      · have hB' : j < q := lt_of_le_of_ne (le_of_not_gt hB) (Ne.symm hqj)
        simp [hA, hB, hB']
      · have hji : ¬ j < q := not_lt_of_gt hB
        simp [hA, hB, hji]
      · exfalso
        have hji : j ≤ i := le_trans (le_of_not_gt hB) (le_of_not_gt hA)
        exact (not_lt_of_ge hji) hij

private lemma over_eq_of_nonCrossing_arcs {ι : Type*} [LinearOrder ι]
    {E : ι → ι → Prop}
    (hlt : ∀ i j, E i j → i < j)
    (hE : ∀ i j k l, i < k → k < j → j < l → E i j → ¬ E k l)
    {i j k l : ι} (hij : E i j) (hkl : E k l)
    (hki : k ≠ i) (hlj : l ≠ j) :
    over k i j = over l i j := by
  have hijlt : i < j := hlt i j hij
  have hkllt : k < l := hlt k l hkl
  have hcross1 : ¬ (i < k ∧ k < j ∧ j < l) := by
    rintro ⟨hik, hkj, hjl⟩
    exact hE i j k l hik hkj hjl hij hkl
  have hcross2 : ¬ (k < i ∧ i < l ∧ l < j) := by
    rintro ⟨hki', hil, hlj'⟩
    exact hE k l i j hki' hil hlj' hkl hij
  have hiff : (i < k ∧ k < j) ↔ (i < l ∧ l < j) := by
    constructor
    · rintro ⟨hik, hkj⟩
      refine ⟨lt_trans hik hkllt, ?_⟩
      rcases lt_or_gt_of_ne hlj with h | h
      · exact h
      · exact (hcross1 ⟨hik, hkj, h⟩).elim
    · rintro ⟨hil, hlj⟩
      refine ⟨?_, lt_trans hkllt hlj⟩
      rcases lt_or_gt_of_ne hki with h | h
      · exact (hcross2 ⟨h, hil, hlj⟩).elim
      · exact h
  rw [Bool.eq_iff_iff, over_eq_true_iff_lt hijlt (q := k),
    over_eq_true_iff_lt hijlt (q := l)]
  exact hiff

private lemma ind_eq_of_not_between {ι : Type*} [LinearOrder ι] {q q' x : ι}
    (hqq' : q < q') (hxq : x ≠ q) (hnot : ¬ (q < x ∧ x < q')) :
    ind q x = ind q' x := by
  unfold ind
  by_cases h : x < q
  · have h' : x < q' := lt_trans h hqq'
    simp [h, h']
  · have hqx : q < x := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hxq)
    have h' : ¬ x < q' := fun hxq' => hnot ⟨hqx, hxq'⟩
    simp [h, h']

private lemma over_eq_of_not_between {ι : Type*} [LinearOrder ι] {q q' a b : ι}
    (hqq' : q < q')
    (haq : a ≠ q) (haq' : a ≠ q') (hbq : b ≠ q) (hbq' : b ≠ q')
    (ha : ¬ (q < a ∧ a < q')) (hb : ¬ (q < b ∧ b < q')) :
    over q a b = over q' a b := by
  rw [over_eq_ind_xor haq hbq, over_eq_ind_xor haq' hbq',
    ind_eq_of_not_between hqq' haq ha, ind_eq_of_not_between hqq' hbq hb]

private lemma classParity_eq_of_eq_vertex {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    (hv : ∀ i j k l, i < k → k < j → j < l → v i = v j → v k = v l → v i = v k)
    {x y : V} (P : G.Walk x y) {p p' q1 q2 : ι}
    (hp : v p = x) (hp' : v p' = y)
    (hq : v q1 = v q2) (hq_off : v q1 ∉ P.support) :
    classParity hG P p p' q1 = classParity hG P p p' q2 := by
  induction P generalizing p q1 with
  | nil =>
      simp only [classParity]
      have hpp' : v p = v p' := hp.trans hp'.symm
      have hne : v p ≠ v q1 := by
        intro h
        apply hq_off
        rw [← h, hp]
        exact SimpleGraph.Walk.start_mem_support _
      exact over_eq_of_eq_vertex hv hpp' hq hne
  | cons h W' ih =>
      rename_i x y z
      have hkvx : v q1 ≠ x := fun h => hq_off (by simp [h])
      have hkvW : v q1 ∉ W'.support := fun h => hq_off (by simp [h])
      have hp_as : v p = v (arcStart hG h) := hp.trans (arcStart_vertex hG h).symm
      have hne : v p ≠ v q1 := fun h => hkvx (by rw [← h, hp])
      have h_first : over q1 p (arcStart hG h) = over q2 p (arcStart hG h) :=
        over_eq_of_eq_vertex hv hp_as hq hne
      have h_tail : classParity hG W' (arcFinish hG h) p' q1 =
          classParity hG W' (arcFinish hG h) p' q2 :=
        ih (p := arcFinish hG h) (q1 := q1)
          (arcFinish_vertex hG h) hp' hq hkvW
      simp only [classParity]
      rw [h_first, h_tail]

private lemma arcParity_eq_of_arc {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    (hlt : ∀ i j, E i j → i < j)
    (hE : ∀ i j k l, i < k → k < j → j < l → E i j → ¬ E k l)
    {x y : V} (P : G.Walk x y) {k l : ι} (hkl : E k l)
    (hk_off : v k ∉ P.support) (hl_off : v l ∉ P.support) :
    arcParity hG P k = arcParity hG P l := by
  induction P with
  | nil => simp [arcParity]
  | cons h W' ih =>
      rename_i x y z
      have hkvx : v k ≠ x := fun h => hk_off (by simp [h])
      have hkvW : v k ∉ W'.support := fun h => hk_off (by simp [h])
      have hlvx : v l ≠ x := fun h => hl_off (by simp [h])
      have hlvW : v l ∉ W'.support := fun h => hl_off (by simp [h])
      have hpa_orient := chosenArc_orientation hG h
      have hpa_mem : ∀ t, t = (chosenArc hG h).1 ∨ t = (chosenArc hG h).2 →
          v t ∈ (SimpleGraph.Walk.cons h W').support := by
        intro t ht
        rcases ht with rfl | rfl
        · rcases hpa_orient with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]
            simp
          · rw [h1]
            exact List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support W')
        · rcases hpa_orient with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [h2]
            exact List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support W')
          · rw [h2]
            simp
      have hk_pa1 : k ≠ (chosenArc hG h).1 := fun h =>
        hk_off (by rw [h]; exact hpa_mem _ (Or.inl rfl))
      have hl_pa2 : l ≠ (chosenArc hG h).2 := fun h =>
        hl_off (by rw [h]; exact hpa_mem _ (Or.inr rfl))
      have h_over_arc : over k (chosenArc hG h).1 (chosenArc hG h).2 =
          over l (chosenArc hG h).1 (chosenArc hG h).2 :=
        over_eq_of_nonCrossing_arcs hlt hE (chosenArc_E hG h) hkl hk_pa1 hl_pa2
      have ih' := ih hkvW hlvW
      simp only [arcParity]
      rw [h_over_arc, ih']

private lemma xor_cancel_right (a b : Bool) : (a ^^ (b ^^ a)) = b := by
  cases a <;> cases b <;> rfl

private noncomputable def walkU {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {a b : ι} (P : G.Walk (v a) (v b)) (q : ι) : Bool :=
  arcParity hG P q ^^ over q a b

private lemma walkU_eq_classParity {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    {a b : ι} (P : G.Walk (v a) (v b)) {q : ι}
    (hq : v q ∉ P.support) :
    walkU hG P q = classParity hG P a b q := by
  unfold walkU
  have h := classParity_xor_arcParity hG P (p := a) (p' := b) (q := q) rfl rfl hq
  rw [← h]
  exact xor_cancel_right (arcParity hG P q) (classParity hG P a b q)

private lemma walkU_eq_of_arc {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    (hlt : ∀ i j, E i j → i < j)
    (hE : ∀ i j k l, i < k → k < j → j < l → E i j → ¬ E k l)
    {a b : ι} (P : G.Walk (v a) (v b))
    (ha : ∀ i j, E i j → ¬ (i < a ∧ a < j))
    (hb : ∀ i j, E i j → ¬ (i < b ∧ b < j))
    {k l : ι} (hkl : E k l)
    (hk_off : v k ∉ P.support) (hl_off : v l ∉ P.support) :
    walkU hG P k = walkU hG P l := by
  have h_arc : arcParity hG P k = arcParity hG P l :=
    arcParity_eq_of_arc hG hlt hE P hkl hk_off hl_off
  have hak : a ≠ k := fun h => hk_off (by rw [← h]; exact P.start_mem_support)
  have hal : a ≠ l := fun h => hl_off (by rw [← h]; exact P.start_mem_support)
  have hbk : b ≠ k := fun h => hk_off (by rw [← h]; exact P.end_mem_support)
  have hbl : b ≠ l := fun h => hl_off (by rw [← h]; exact P.end_mem_support)
  have hkl' : k < l := hlt k l hkl
  have h_over : over k a b = over l a b :=
    over_eq_of_not_between hkl' hak hal hbk hbl (ha k l hkl) (hb k l hkl)
  unfold walkU
  rw [h_over, h_arc]

private lemma walkU_eq_of_walk {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    (hlt : ∀ i j, E i j → i < j)
    (hE : ∀ i j k l, i < k → k < j → j < l → E i j → ¬ E k l)
    (hv : ∀ i j k l, i < k → k < j → j < l → v i = v j → v k = v l → v i = v k)
    {a b : ι} (P : G.Walk (v a) (v b))
    (ha : ∀ i j, E i j → ¬ (i < a ∧ a < j))
    (hb : ∀ i j, E i j → ¬ (i < b ∧ b < j))
    {x y : V} (Q : G.Walk x y) {p p' : ι}
    (hp : v p = x) (hp' : v p' = y)
    (hp_off : v p ∉ P.support) (hp'_off : v p' ∉ P.support)
    (hQoff : ∀ z ∈ Q.support, z ∉ P.support) :
    walkU hG P p = walkU hG P p' := by
  induction Q generalizing p with
  | nil =>
      have hpp' : v p = v p' := hp.trans hp'.symm
      rw [walkU_eq_classParity hG P hp_off, walkU_eq_classParity hG P hp'_off]
      exact classParity_eq_of_eq_vertex hG hv P rfl rfl hpp' hp_off
  | cons h Q' ih =>
      rename_i x y z
      have hx_off : x ∉ P.support := fun hx =>
        hQoff x (SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons h Q')) hx
      have hy_off : y ∉ P.support := fun hy =>
        hQoff y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support Q')) hy
      have has_off : v (arcStart hG h) ∉ P.support := by
        rw [arcStart_vertex hG h]
        exact hx_off
      have haf_off : v (arcFinish hG h) ∉ P.support := by
        rw [arcFinish_vertex hG h]
        exact hy_off
      have h_step1 : walkU hG P p = walkU hG P (arcStart hG h) := by
        rw [walkU_eq_classParity hG P hp_off, walkU_eq_classParity hG P has_off]
        exact classParity_eq_of_eq_vertex hG hv P rfl rfl
          (hp.trans (arcStart_vertex hG h).symm) hp_off
      have hpa1_off : v (chosenArc hG h).1 ∉ P.support := by
        rcases chosenArc_orientation hG h with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact hx_off
        · rw [h1]; exact hy_off
      have hpa2_off : v (chosenArc hG h).2 ∉ P.support := by
        rcases chosenArc_orientation hG h with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact hy_off
        · rw [h2]; exact hx_off
      have h_step2 : walkU hG P (arcStart hG h) = walkU hG P (arcFinish hG h) := by
        have h_arc := walkU_eq_of_arc hG hlt hE P ha hb
          (chosenArc_E hG h) hpa1_off hpa2_off
        rcases arcStart_finish_eq hG h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact h_arc
        · rw [h1, h2]; exact h_arc.symm
      have hQ'off : ∀ z ∈ Q'.support, z ∉ P.support := fun z hz =>
        hQoff z (List.mem_cons_of_mem x hz)
      have h_step3 : walkU hG P (arcFinish hG h) = walkU hG P p' :=
        ih (p := arcFinish hG h) (arcFinish_vertex hG h) hp' haf_off hQ'off
      exact h_step1.trans (h_step2.trans h_step3)

private lemma arcParity_eq_false_of_no_inside {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    (hlt : ∀ i j, E i j → i < j)
    {x y : V} (P : G.Walk x y) {q : ι}
    (hq : ∀ i j, E i j → ¬ (i < q ∧ q < j)) :
    arcParity hG P q = false := by
  induction P with
  | nil => simp [arcParity]
  | cons h W' ih =>
      have hpa : E (chosenArc hG h).1 (chosenArc hG h).2 := chosenArc_E hG h
      have hno : ¬ (over q (chosenArc hG h).1 (chosenArc hG h).2 = true) := by
        intro ho
        have hbetween := (over_eq_true_iff_lt (hlt _ _ hpa)).mp ho
        exact hq _ _ hpa hbetween
      have hofalse : over q (chosenArc hG h).1 (chosenArc hG h).2 = false := by
        cases ho : over q (chosenArc hG h).1 (chosenArc hG h).2 <;> simp_all
      simp only [arcParity]
      rw [hofalse]
      simpa using ih

/-- **Crossing of two walks.** On a line of positions, let the arcs `E i j`, `i < j`,
be pairwise non-crossing, and let positions of two different vertices never cross either.
If `d ≤ b ≤ c ≤ a` are not strictly inside an arc, then a walk from the vertex of `a`
to that of `b` and a walk from the vertex of `c` to that of `d`, both along arcs,
have a common vertex. -/
theorem exists_mem_support_of_nonCrossing {ι V : Type*} [LinearOrder ι] {v : ι → V}
    {E : ι → ι → Prop} {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y → ∃ i j, E i j ∧
      ((v i = x ∧ v j = y) ∨ (v i = y ∧ v j = x)))
    (hlt : ∀ i j, E i j → i < j)
    (hE : ∀ i j k l, i < k → k < j → j < l → E i j → ¬ E k l)
    (hv : ∀ i j k l, i < k → k < j → j < l → v i = v j → v k = v l → v i = v k)
    {a b c d : ι} (hdb : d ≤ b) (hbc : b ≤ c) (hca : c ≤ a)
    (ha : ∀ i j, E i j → ¬ (i < a ∧ a < j))
    (hb : ∀ i j, E i j → ¬ (i < b ∧ b < j))
    (hc : ∀ i j, E i j → ¬ (i < c ∧ c < j))
    (hd : ∀ i j, E i j → ¬ (i < d ∧ d < j))
    (P : G.Walk (v a) (v b)) (Q : G.Walk (v c) (v d)) :
    ∃ x, x ∈ P.support ∧ x ∈ Q.support := by
  by_contra hnone
  have hP_Q : ∀ z, z ∈ P.support → z ∉ Q.support := by
    intro z hzP hzQ
    exact hnone ⟨z, hzP, hzQ⟩
  have hQoff : ∀ z ∈ Q.support, z ∉ P.support := by
    intro z hzQ hzP
    exact hP_Q z hzP hzQ
  have hbc_ne : b ≠ c := by
    intro hbc_eq
    apply hP_Q (v b) (SimpleGraph.Walk.end_mem_support P)
    rw [hbc_eq]
    exact SimpleGraph.Walk.start_mem_support Q
  have hca_ne : c ≠ a := by
    intro hca_eq
    apply hP_Q (v c) ?_ (SimpleGraph.Walk.start_mem_support Q)
    rw [hca_eq]
    exact SimpleGraph.Walk.start_mem_support P
  have hbc_lt : b < c := lt_of_le_of_ne hbc hbc_ne
  have hca_lt : c < a := lt_of_le_of_ne hca hca_ne
  have hba_lt : b < a := lt_trans hbc_lt hca_lt
  have hcQ : v c ∈ Q.support := SimpleGraph.Walk.start_mem_support Q
  have hdQ : v d ∈ Q.support := SimpleGraph.Walk.end_mem_support Q
  have hc_off : v c ∉ P.support := hQoff (v c) hcQ
  have hd_off : v d ∉ P.support := hQoff (v d) hdQ
  have hU_eq : walkU hG P c = walkU hG P d :=
    walkU_eq_of_walk hG hlt hE hv P ha hb Q rfl rfl hc_off hd_off hQoff
  have hUc : walkU hG P c = true := by
    unfold walkU
    have harc : arcParity hG P c = false :=
      arcParity_eq_false_of_no_inside hG hlt P hc
    have hover : over c a b = true := by
      unfold over
      have hcond : (a < c ∧ c < b) ∨ (b < c ∧ c < a) := Or.inr ⟨hbc_lt, hca_lt⟩
      simp [hcond]
    rw [harc, hover]
    simp
  have hUd : walkU hG P d = false := by
    unfold walkU
    have harc : arcParity hG P d = false :=
      arcParity_eq_false_of_no_inside hG hlt P hd
    have hover : over d a b = false := by
      unfold over
      have hnot1 : ¬ (a < d ∧ d < b) := by
        rintro ⟨had, _⟩
        exact (not_lt_of_gt hba_lt) (lt_of_lt_of_le had hdb)
      have hnot2 : ¬ (b < d ∧ d < a) := by
        rintro ⟨hbd, _⟩
        exact (not_lt_of_ge hdb) hbd
      have hnot : ¬ ((a < d ∧ d < b) ∨ (b < d ∧ d < a)) := by
        rintro (h | h)
        · exact hnot1 h
        · exact hnot2 h
      simp [hnot]
    rw [harc, hover]
    simp
  rw [hUc, hUd] at hU_eq
  exact Bool.noConfusion hU_eq

end BrownianMap

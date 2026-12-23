/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CutGraph
public import BrownianMap.Geometry.NonCrossingWalks
public import Mathlib.Order.Sum.Order

/-!
# Two walks between the boundaries of the cut graph meet

If a walk in the cut graph of a labelled contour goes from the right boundary at
`j'` to the left boundary at `j`, and another goes from the right boundary at `i`
to the left boundary at `i`, with `i` between `j` and `j'`, then the two walks
share a vertex.
-/

@[expose] public section

namespace BrownianMap

variable {V : Type*}

private lemma exists_eq_of_le_le {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) {p q : ℕ} (hpq : p ≤ q) {L : ℤ}
    (hq : cutLabelAt c N ℓ q ≤ L) (hp : L ≤ cutLabelAt c N ℓ p) :
    ∃ r, p ≤ r ∧ r ≤ q ∧ cutLabelAt c N ℓ r = L := by
  let S := {r : ℕ | p ≤ r ∧ cutLabelAt c N ℓ r ≤ L}
  have hS : S.Nonempty := ⟨q, hpq, hq⟩
  have hmem := Nat.sInf_mem hS
  have hmem1 : p ≤ sInf S := hmem.1
  have hmem2 : cutLabelAt c N ℓ (sInf S) ≤ L := hmem.2
  refine ⟨sInf S, hmem1, Nat.sInf_le ⟨hpq, hq⟩, ?_⟩
  by_cases hlt : sInf S = p
  · rw [hlt] at hmem2 ⊢
    omega
  · have hgt : p < sInf S := lt_of_le_of_ne hmem1 (Ne.symm hlt)
    have hnotmem : sInf S - 1 ∉ S := by
      intro hmem'
      have := Nat.sInf_le hmem'
      omega
    have hprev : L < cutLabelAt c N ℓ (sInf S - 1) := by
      by_contra hle'
      exact hnotmem ⟨by omega, le_of_not_gt hle'⟩
    have hsub := h.sub_one_le_cutLabelAt (sInf S - 1)
    have hsucc : sInf S - 1 + 1 = sInf S := by omega
    rw [hsucc] at hsub
    omega

private noncomputable def phi (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (s : ℕ) : ℕ :=
  sInf {p | cutLabelAt c N ℓ p = ℓ (c 0) - s}

private lemma phi_set_nonempty {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) (s : ℕ) :
    ({p | cutLabelAt c N ℓ p = ℓ (c 0) - s} : Set ℕ).Nonempty :=
  ⟨N + s, h.cutLabelAt_add s⟩

private lemma phi_label {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) (s : ℕ) :
    cutLabelAt c N ℓ (phi c N ℓ s) = ℓ (c 0) - s :=
  Nat.sInf_mem (phi_set_nonempty h s)

private lemma label_gt_of_lt_phi {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) {k s : ℕ} (hk : k < phi c N ℓ s) :
    ℓ (c 0) - s < cutLabelAt c N ℓ k := by
  by_contra hle'
  have hle : cutLabelAt c N ℓ k ≤ ℓ (c 0) - s := le_of_not_gt hle'
  have h0 : ℓ (c 0) - s ≤ cutLabelAt c N ℓ 0 := by
    rw [cutLabelAt_of_le c N ℓ (p := 0) (Nat.zero_le N)]
    omega
  obtain ⟨r, -, hrk, hr⟩ := exists_eq_of_le_le h (Nat.zero_le k) hle h0
  have hphi_le : phi c N ℓ s ≤ r :=
    Nat.sInf_le (show r ∈ {p | cutLabelAt c N ℓ p = ℓ (c 0) - s} from hr)
  omega

private lemma phi_mono {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) {s t : ℕ} (hst : s ≤ t) :
    phi c N ℓ s ≤ phi c N ℓ t := by
  by_contra hlt
  have hlt' : phi c N ℓ t < phi c N ℓ s := lt_of_not_ge hlt
  have h1 := label_gt_of_lt_phi h hlt'
  have h2 := phi_label h t
  have h3 : (s : ℤ) ≤ (t : ℤ) := Nat.cast_le.2 hst
  omega

private lemma not_arc_phi {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) {i l s : ℕ} (harc : IsCutArc c N ℓ i l) :
    ¬ (i < phi c N ℓ s ∧ phi c N ℓ s < l) := by
  rintro ⟨h1, h2⟩
  have hle := harc.2.2 (phi c N ℓ s) h1.le h2
  have hgt := label_gt_of_lt_phi h h1
  have hlab := phi_label h s
  omega

private lemma cutVertex_inl_iff {c : ℕ → V} {N p : ℕ} {u : V} :
    cutVertex c N p = .inl u ↔ p ≤ N ∧ c p = u := by
  by_cases hp : p ≤ N
  · simp [cutVertex, hp]
  · simp [cutVertex, hp]

private lemma cutVertex_inr_iff {c : ℕ → V} {N p r : ℕ} :
    cutVertex c N p = .inr r ↔ p = N + r + 1 := by
  by_cases hp : p ≤ N
  · have hne : p ≠ N + r + 1 := by omega
    simp [cutVertex, hp, hne]
  · simp only [cutVertex, hp, ite_false, Sum.inr.injEq]
    constructor <;> intro h <;> omega

private lemma cutRight_inl_iff {c : ℕ → V} {N r : ℕ} {u : V} :
    cutRight c N r = .inl u ↔ r = 0 ∧ c N = u := by
  unfold cutRight
  rw [cutVertex_inl_iff]
  constructor
  · rintro ⟨hle, hc⟩
    have hr : r = 0 := by omega
    exact ⟨hr, by simpa [hr] using hc⟩
  · rintro ⟨rfl, hc⟩
    exact ⟨le_rfl, hc⟩

private lemma cutRight_inr_iff {c : ℕ → V} {N r s : ℕ} :
    cutRight c N r = .inr s ↔ r = s + 1 := by
  unfold cutRight
  rw [cutVertex_inr_iff]
  omega

private def crossV (c : ℕ → V) (N : ℕ) : ℕ ⊕ ℕᵒᵈ → V ⊕ ℕ
  | Sum.inl p => cutVertex c N p
  | Sum.inr r => cutRight c N (OrderDual.ofDual r)

private def crossE (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) :
    ℕ ⊕ ℕᵒᵈ → ℕ ⊕ ℕᵒᵈ → Prop
  | Sum.inl i, Sum.inl j => IsCutArc c N ℓ i j
  | _, _ => False

private lemma inr_zero_max (x : ℕ ⊕ ℕᵒᵈ) :
    toLex x ≤ (Sum.inrₗ (0 : ℕᵒᵈ) : ℕ ⊕ₗ ℕᵒᵈ) := by
  rcases x with (p | r)
  · exact le_of_lt (Sum.Lex.inl_lt_inr p (0 : ℕᵒᵈ))
  · rw [Sum.Lex.inr_le_inr_iff]
    exact le_top

private lemma crossE_lt {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    {i j : ℕ ⊕ ℕᵒᵈ} (h : crossE c N ℓ i j) : toLex i < toLex j := by
  rcases i with (p | r) <;> rcases j with (q | t)
  · exact Sum.Lex.inl_lt_inl_iff.2 h.1
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h

private lemma crossE_nonCrossing {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    {i j k l : ℕ ⊕ ℕᵒᵈ}
    (hik : toLex i < toLex k) (hkj : toLex k < toLex j)
    (hjl : toLex j < toLex l) (hij : crossE c N ℓ i j) :
    ¬ crossE c N ℓ k l := by
  rcases i with (a | r) <;> rcases j with (b | s) <;>
    rcases k with (c' | t) <;> rcases l with (d | u)
  · intro hkl
    have hab : a < b := hij.1
    have hcd : c' < d := hkl.1
    have hac : a < c' := Sum.Lex.inl_lt_inl_iff.1 hik
    have hcb : c' < b := Sum.Lex.inl_lt_inl_iff.1 hkj
    have hbd : b < d := Sum.Lex.inl_lt_inl_iff.1 hjl
    have h1 : cutLabelAt c N ℓ a ≤ cutLabelAt c N ℓ c' :=
      hij.2.2 c' hac.le hcb
    have h2 : cutLabelAt c N ℓ c' ≤ cutLabelAt c N ℓ b :=
      hkl.2.2 b hcb.le hbd
    have h3 : cutLabelAt c N ℓ b = cutLabelAt c N ℓ a - 1 := hij.2.1
    omega
  all_goals
    first
    | exact fun hkl => hkl
    | exact fun _ => False.elim hij

private lemma crossV_eq_inr_parts {c : ℕ → V} {N : ℕ}
    {i j : ℕ ⊕ ℕᵒᵈ} {s : ℕ}
    (hij : toLex i < toLex j) (hvi : crossV c N i = .inr s)
    (hvj : crossV c N j = .inr s) :
    i = Sum.inl (N + s + 1) ∧ j = Sum.inr (OrderDual.toDual (s + 1)) := by
  rcases i with (p | r) <;> rcases j with (q | t)
  · have hp : p = N + s + 1 := cutVertex_inr_iff.1 hvi
    have hq : q = N + s + 1 := cutVertex_inr_iff.1 hvj
    have hlt : p < q := Sum.Lex.inl_lt_inl_iff.1 hij
    omega
  · have hp : p = N + s + 1 := cutVertex_inr_iff.1 hvi
    have ht : OrderDual.ofDual t = s + 1 := cutRight_inr_iff.1 hvj
    refine ⟨?_, ?_⟩
    · rw [hp]
    · exact congrArg Sum.inr ht
  · exact False.elim (Sum.Lex.not_inr_lt_inl hij)
  · have hr : OrderDual.ofDual r = s + 1 := cutRight_inr_iff.1 hvi
    have ht : OrderDual.ofDual t = s + 1 := cutRight_inr_iff.1 hvj
    have hlt : OrderDual.ofDual t < OrderDual.ofDual r := by
      simpa using Sum.Lex.inr_lt_inr_iff.1 hij
    omega

private lemma crossV_eq_inr_of_between {c : ℕ → V} {N : ℕ}
    {k : ℕ ⊕ ℕᵒᵈ} {s : ℕ}
    (hik : toLex (Sum.inl (N + s + 1)) < toLex k)
    (hkj : toLex k < toLex (Sum.inr (OrderDual.toDual (s + 1)))) :
    ∃ s', s < s' ∧ crossV c N k = .inr s' := by
  rcases k with (q | t)
  · have hq : N + s + 1 < q := Sum.Lex.inl_lt_inl_iff.1 hik
    refine ⟨q - N - 1, by omega, ?_⟩
    rw [crossV, cutVertex_inr_iff]
    omega
  · have hkj' : t < OrderDual.toDual (s + 1) := Sum.Lex.inr_lt_inr_iff.1 hkj
    have ht : s + 1 < OrderDual.ofDual t :=
      (OrderDual.toDual_lt_toDual (a := OrderDual.ofDual t) (b := s + 1)).1 hkj'
    refine ⟨OrderDual.ofDual t - 1, by omega, ?_⟩
    rw [crossV, cutRight_inr_iff]
    omega

private lemma crossV_of_gt_inr_right {c : ℕ → V} {N : ℕ}
    {l : ℕ ⊕ ℕᵒᵈ} {s : ℕ}
    (hjl : toLex (Sum.inr (OrderDual.toDual (s + 1))) < toLex l) :
    (∃ s'', s'' < s ∧ crossV c N l = .inr s'') ∨ crossV c N l = .inl (c N) := by
  rcases l with (q | u)
  · exact False.elim (Sum.Lex.not_inr_lt_inl hjl)
  · have hjl' : OrderDual.toDual (s + 1) < u := Sum.Lex.inr_lt_inr_iff.1 hjl
    have hu : OrderDual.ofDual u < s + 1 :=
      (OrderDual.toDual_lt_toDual (a := s + 1) (b := OrderDual.ofDual u)).1 hjl'
    by_cases hu0 : OrderDual.ofDual u = 0
    · right
      rw [crossV, cutRight_inl_iff]
      exact ⟨hu0, rfl⟩
    · left
      refine ⟨OrderDual.ofDual u - 1, by omega, ?_⟩
      rw [crossV, cutRight_inr_iff]
      omega

private lemma crossV_nonCrossing {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) {i j k l : ℕ ⊕ ℕᵒᵈ}
    (hik : toLex i < toLex k) (hkj : toLex k < toLex j)
    (hjl : toLex j < toLex l)
    (hij : crossV c N i = crossV c N j)
    (hkl : crossV c N k = crossV c N l) :
    crossV c N i = crossV c N k := by
  have hij_lt : toLex i < toLex j := lt_trans hik hkj
  cases hvi : crossV c N i with
  | inr s =>
      have hvj : crossV c N j = .inr s := by rw [← hij]; exact hvi
      obtain ⟨hi, hj⟩ := crossV_eq_inr_parts hij_lt hvi hvj
      rw [hi] at hik
      rw [hj] at hkj hjl
      obtain ⟨s', hs', hk⟩ := crossV_eq_inr_of_between hik hkj
      rcases crossV_of_gt_inr_right hjl with ⟨s'', hs'', hl⟩ | hl
      · rw [hk, hl] at hkl
        have heq : s' = s'' := by simpa using hkl
        exact False.elim (by omega)
      · rw [hk, hl] at hkl
        exact False.elim (nomatch hkl)
  | inl u =>
      have hvj : crossV c N j = .inl u := by rw [← hij]; exact hvi
      rcases i with (p | r)
      · have hjp : p ≤ N ∧ c p = u := cutVertex_inl_iff.1 hvi
        rcases j with (q | s)
        · have hjq : q ≤ N ∧ c q = u := cutVertex_inl_iff.1 hvj
          have hpq : p < q := Sum.Lex.inl_lt_inl_iff.1 hij_lt
          have hcpq : c p = c q := by rw [hjp.2, hjq.2]
          rcases k with (p'' | t)
          · have hp'' : p < p'' := Sum.Lex.inl_lt_inl_iff.1 hik
            have hp''q : p'' < q := Sum.Lex.inl_lt_inl_iff.1 hkj
            have hp''N : p'' ≤ N := le_trans hp''q.le hjq.1
            have hk_v : crossV c N (Sum.inl p'') = .inl (c p'') := by
              rw [crossV, cutVertex_inl_iff]
              exact ⟨hp''N, rfl⟩
            rcases l with (q' | t')
            · have hqq' : q < q' := Sum.Lex.inl_lt_inl_iff.1 hjl
              have hq'cross : crossV c N (Sum.inl q') = .inl (c p'') := by
                rw [← hkl]
                exact hk_v
              have hq'inl : cutVertex c N q' = .inl (c p'') := by
                simpa [crossV] using hq'cross
              have hq'N : q' ≤ N := (cutVertex_inl_iff.1 hq'inl).1
              have hc : c p'' = c q' := ((cutVertex_inl_iff.1 hq'inl).2).symm
              have heq := h.eq_of_lt p q p'' q' hp'' hp''q hqq' hq'N hcpq hc
              have hu : u = c p'' := by rw [← hjp.2, heq]
              rw [hu]
              exact hk_v.symm
            · have hl_cross : crossV c N (Sum.inr t') = .inl (c p'') := by
                rw [← hkl]
                exact hk_v
              have hl_inl : cutRight c N (OrderDual.ofDual t') = .inl (c p'') := by
                simpa [crossV] using hl_cross
              have ht' : OrderDual.ofDual t' = 0 ∧ c N = c p'' :=
                cutRight_inl_iff.1 hl_inl
              by_cases hqN : q = N
              · have hu : u = c N := by rw [← hjq.2, hqN]
                rw [hu, hk_v, ht'.2]
              · have hqN' : q < N := lt_of_le_of_ne hjq.1 hqN
                have heq := h.eq_of_lt p q p'' N hp'' hp''q hqN' le_rfl hcpq ht'.2.symm
                have hu : u = c p'' := by rw [← hjp.2, heq]
                rw [hu]
                exact hk_v.symm
          · exact False.elim (Sum.Lex.not_inr_lt_inl hkj)
        · have hs : OrderDual.ofDual s = 0 := (cutRight_inl_iff.1 hvj).1
          have hs' : s = OrderDual.toDual (0 : ℕ) := by
            rw [← OrderDual.toDual_ofDual s, hs]
          rw [hs'] at hjl
          exact False.elim (not_lt_of_ge (inr_zero_max l) hjl)
      · have hr : OrderDual.ofDual r = 0 := (cutRight_inl_iff.1 hvi).1
        have hr' : r = OrderDual.toDual (0 : ℕ) := by
          rw [← OrderDual.toDual_ofDual r, hr]
        rw [hr'] at hik
        exact False.elim (not_lt_of_ge (inr_zero_max k) hik)

private lemma crossE_inl_parts {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    {i j : ℕ ⊕ ℕᵒᵈ} (h : crossE c N ℓ i j) :
    ∃ a b, i = Sum.inl a ∧ j = Sum.inl b := by
  rcases i with (a | x) <;> rcases j with (b | y)
  · exact ⟨a, b, rfl, rfl⟩
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h

private lemma not_arc_inr {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ} (r : ℕ)
    {i j : ℕ ⊕ₗ ℕᵒᵈ}
    (hij : crossE c N ℓ (ofLex i) (ofLex j)) :
    ¬ (i < Sum.inrₗ (OrderDual.toDual r) ∧
      Sum.inrₗ (OrderDual.toDual r) < j) := by
  rintro ⟨-, hlt⟩
  obtain ⟨a, b, hi, hj⟩ := crossE_inl_parts hij
  have hj' : j = Sum.inlₗ b := by rw [← toLex_ofLex j, hj]
  rw [hj'] at hlt
  exact Sum.Lex.not_inr_lt_inl hlt

private lemma not_arc_phi' {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) (s : ℕ) {i j : ℕ ⊕ₗ ℕᵒᵈ}
    (hij : crossE c N ℓ (ofLex i) (ofLex j)) :
    ¬ (i < Sum.inlₗ (phi c N ℓ s) ∧ Sum.inlₗ (phi c N ℓ s) < j) := by
  rintro ⟨h1, h2⟩
  obtain ⟨a, b, hi, hj⟩ := crossE_inl_parts hij
  have hi' : i = Sum.inlₗ a := by rw [← toLex_ofLex i, hi]
  have hj' : j = Sum.inlₗ b := by rw [← toLex_ofLex j, hj]
  rw [hi'] at h1
  rw [hj'] at h2
  have ha : a < phi c N ℓ s := Sum.Lex.inl_lt_inl_iff.1 h1
  have hb : phi c N ℓ s < b := Sum.Lex.inl_lt_inl_iff.1 h2
  have harc : IsCutArc c N ℓ a b := by simpa [hi, hj, crossE] using hij
  exact not_arc_phi h harc ⟨ha, hb⟩

private lemma meet_of_nonCrossing {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) {a b cc d : ℕ ⊕ₗ ℕᵒᵈ}
    (hdb : d ≤ b) (hbc : b ≤ cc) (hca : cc ≤ a)
    (ha : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < a ∧ a < y))
    (hb : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < b ∧ b < y))
    (hc : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < cc ∧ cc < y))
    (hd : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < d ∧ d < y))
    (P : (cutGraph c N ℓ).Walk (crossV c N (ofLex a)) (crossV c N (ofLex b)))
    (Q : (cutGraph c N ℓ).Walk (crossV c N (ofLex cc)) (crossV c N (ofLex d))) :
    ∃ x ∈ P.support, x ∈ Q.support := by
  let v : (ℕ ⊕ₗ ℕᵒᵈ) → V ⊕ ℕ := fun x => crossV c N (ofLex x)
  let E : (ℕ ⊕ₗ ℕᵒᵈ) → (ℕ ⊕ₗ ℕᵒᵈ) → Prop :=
    fun x y => crossE c N ℓ (ofLex x) (ofLex y)
  have hG : ∀ x y, (cutGraph c N ℓ).Adj x y →
      ∃ a b, E a b ∧ ((v a = x ∧ v b = y) ∨ (v a = y ∧ v b = x)) := by
    rintro x y ⟨p, q, harc, hxy⟩
    refine ⟨Sum.inlₗ p, Sum.inlₗ q, ?_, ?_⟩
    · simpa [E, crossE] using harc
    · simpa [v, crossV] using hxy
  have hlt : ∀ a b, E a b → a < b := by
    intro a b hab
    simpa [E] using crossE_lt hab
  have hE : ∀ a b c' d, a < c' → c' < b → b < d → E a b → ¬ E c' d := by
    intro a b c' d hac hcb hbd hab
    have hac' : toLex (ofLex a) < toLex (ofLex c') := by simpa using hac
    have hcb' : toLex (ofLex c') < toLex (ofLex b) := by simpa using hcb
    have hbd' : toLex (ofLex b) < toLex (ofLex d) := by simpa using hbd
    exact crossE_nonCrossing hac' hcb' hbd' hab
  have hv : ∀ a b c' d, a < c' → c' < b → b < d →
      v a = v b → v c' = v d → v a = v c' := by
    intro a b c' d hac hcb hbd hab hcd
    have hac' : toLex (ofLex a) < toLex (ofLex c') := by simpa using hac
    have hcb' : toLex (ofLex c') < toLex (ofLex b) := by simpa using hcb
    have hbd' : toLex (ofLex b) < toLex (ofLex d) := by simpa using hbd
    exact crossV_nonCrossing h hac' hcb' hbd' hab hcd
  exact exists_mem_support_of_nonCrossing hG hlt hE hv hdb hbc hca ha hb hc hd P Q

private lemma exists_mem_support_of_ge {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) {i j j' : ℕ} (hj'i : j' ≤ i) (hij : i ≤ j)
    (P : (cutGraph c N ℓ).Walk (cutRight c N j') (cutLeft c N ℓ j))
    (Q : (cutGraph c N ℓ).Walk (cutRight c N i) (cutLeft c N ℓ i)) :
    ∃ x ∈ P.support, x ∈ Q.support := by
  let a : ℕ ⊕ₗ ℕᵒᵈ := Sum.inrₗ (OrderDual.toDual j')
  let b : ℕ ⊕ₗ ℕᵒᵈ := Sum.inlₗ (phi c N ℓ j)
  let cc : ℕ ⊕ₗ ℕᵒᵈ := Sum.inrₗ (OrderDual.toDual i)
  let d : ℕ ⊕ₗ ℕᵒᵈ := Sum.inlₗ (phi c N ℓ i)
  have hdb : d ≤ b := by
    dsimp [d, b]
    rw [Sum.Lex.inl_le_inl_iff]
    exact phi_mono h hij
  have hbc : b ≤ cc := by
    dsimp [b, cc]
    exact Sum.Lex.inl_le_inr _ _
  have hca : cc ≤ a := by
    dsimp [cc, a]
    rw [Sum.Lex.inr_le_inr_iff]
    exact (OrderDual.toDual_le_toDual).2 hj'i
  have ha : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < a ∧ a < y) := by
    intro x y hxy
    dsimp [a]
    exact not_arc_inr j' hxy
  have hb : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < b ∧ b < y) := by
    intro x y hxy
    dsimp [b]
    exact not_arc_phi' h j hxy
  have hc : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < cc ∧ cc < y) := by
    intro x y hxy
    dsimp [cc]
    exact not_arc_inr i hxy
  have hd : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < d ∧ d < y) := by
    intro x y hxy
    dsimp [d]
    exact not_arc_phi' h i hxy
  exact meet_of_nonCrossing h hdb hbc hca ha hb hc hd
    (show (cutGraph c N ℓ).Walk (crossV c N (ofLex a)) (crossV c N (ofLex b)) from P)
    (show (cutGraph c N ℓ).Walk (crossV c N (ofLex cc)) (crossV c N (ofLex d)) from Q)

private lemma exists_mem_support_of_le {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) {i j j' : ℕ} (hji : j ≤ i) (hij' : i ≤ j')
    (P : (cutGraph c N ℓ).Walk (cutRight c N j') (cutLeft c N ℓ j))
    (Q : (cutGraph c N ℓ).Walk (cutRight c N i) (cutLeft c N ℓ i)) :
    ∃ x ∈ P.support, x ∈ Q.support := by
  let a : ℕ ⊕ₗ ℕᵒᵈ := Sum.inrₗ (OrderDual.toDual i)
  let b : ℕ ⊕ₗ ℕᵒᵈ := Sum.inlₗ (phi c N ℓ i)
  let cc : ℕ ⊕ₗ ℕᵒᵈ := Sum.inrₗ (OrderDual.toDual j')
  let d : ℕ ⊕ₗ ℕᵒᵈ := Sum.inlₗ (phi c N ℓ j)
  have hdb : d ≤ b := by
    dsimp [d, b]
    rw [Sum.Lex.inl_le_inl_iff]
    exact phi_mono h hji
  have hbc : b ≤ cc := by
    dsimp [b, cc]
    exact Sum.Lex.inl_le_inr _ _
  have hca : cc ≤ a := by
    dsimp [cc, a]
    rw [Sum.Lex.inr_le_inr_iff]
    exact (OrderDual.toDual_le_toDual).2 hij'
  have ha : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < a ∧ a < y) := by
    intro x y hxy
    dsimp [a]
    exact not_arc_inr i hxy
  have hb : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < b ∧ b < y) := by
    intro x y hxy
    dsimp [b]
    exact not_arc_phi' h i hxy
  have hc : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < cc ∧ cc < y) := by
    intro x y hxy
    dsimp [cc]
    exact not_arc_inr j' hxy
  have hd : ∀ x y, crossE c N ℓ (ofLex x) (ofLex y) → ¬ (x < d ∧ d < y) := by
    intro x y hxy
    dsimp [d]
    exact not_arc_phi' h j hxy
  rcases meet_of_nonCrossing h hdb hbc hca ha hb hc hd
    (show (cutGraph c N ℓ).Walk (crossV c N (ofLex a)) (crossV c N (ofLex b)) from Q)
    (show (cutGraph c N ℓ).Walk (crossV c N (ofLex cc)) (crossV c N (ofLex d)) from P)
    with ⟨x, hxQ, hxP⟩
  exact ⟨x, hxP, hxQ⟩

/-- **Two walks between the boundaries of the cut graph meet.** Let `P` go from the
vertex number `j'` of the right boundary to the vertex number `j` of the left
boundary, and let `Q` go from the vertex number `i` of the right boundary to the
vertex number `i` of the left boundary. If `i` is between `j` and `j'`, then `P`
and `Q` have a common vertex. -/
theorem IsLabelledContour.exists_mem_support {c : ℕ → V} {N : ℕ}
    {ℓ : V → ℤ} (h : IsLabelledContour c N ℓ) {i j j' : ℕ}
    (hij : (j' ≤ i ∧ i ≤ j) ∨ (j ≤ i ∧ i ≤ j'))
    (P : (cutGraph c N ℓ).Walk (cutRight c N j') (cutLeft c N ℓ j))
    (Q : (cutGraph c N ℓ).Walk (cutRight c N i) (cutLeft c N ℓ i)) :
    ∃ x ∈ P.support, x ∈ Q.support := by
  rcases hij with ⟨hj'i, hij⟩ | ⟨hji, hij'⟩
  · exact exists_mem_support_of_ge h hj'i hij P Q
  · exact exists_mem_support_of_le h hji hij' P Q

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.TreeLaw
public import BrownianMap.Snake.ExcursionMoments
public import BrownianMap.Probability.Kolmogorov
public import BGW.Tree.ContourBracket
public import BGW.StableTrees.ExactContourClock
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Moments of the contour of a uniform plane tree

The discrete contour is a bijection from plane trees with `n` edges to nonnegative unit-step
paths of length `2 n` from `0` to `0`. Counting the trees with prescribed contour heights at
two times yields uniform moment bounds for the rescaled contour, and hence uniform moment bounds
for the Hölder norms of the rescaled contour below exponent `1 / 2`.
-/

@[expose] public section

open MeasureTheory BGW Finset
open scoped unitInterval ENNReal NNReal

namespace BrownianMap

private abbrev contourStep (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

private theorem contour_node_cons (t : PlaneTree) (ts : List PlaneTree) :
    (PlaneTree.node (t :: ts)).contour =
      0 :: (t.contour.map Nat.succ ++ (PlaneTree.node ts).contour) := by
  rw [PlaneTree.contour_node]
  simp only [List.map_cons, List.flatten_cons, List.append_assoc]
  rw [PlaneTree.contour_node]
  simp

private lemma eq_of_cons_map_succ_append_eq {c₁ c₂ d₁ d₂ : List ℕ}
    (hd₁ : d₁.head? = some 0) (hd₂ : d₂.head? = some 0)
    (h : c₁.map Nat.succ ++ d₁ = c₂.map Nat.succ ++ d₂) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  induction c₁ generalizing c₂ with
  | nil =>
    simp only [List.map_nil, List.nil_append] at h
    cases c₂ with
    | nil => simpa using h
    | cons b c₂' =>
      have hh : d₁.head? = some (b + 1) := by rw [h]; simp
      rw [hd₁] at hh
      have h01 : (0 : ℕ) = b + 1 := Option.some.inj hh
      omega
  | cons a c₁' ih =>
    cases c₂ with
    | nil =>
      simp only [List.map_nil, List.nil_append] at h
      have hh : d₂.head? = some (a + 1) := by rw [← h]; simp
      rw [hd₂] at hh
      have h01 : (0 : ℕ) = a + 1 := Option.some.inj hh
      omega
    | cons b c₂' =>
      simp only [List.map_cons, List.cons_append] at h
      obtain ⟨hab, htail⟩ := List.cons.inj h
      have hab' : a = b := Nat.succ_injective hab
      have hrec := ih htail
      exact ⟨by rw [hab', hrec.1], hrec.2⟩

private lemma mem_of_getLast?_eq_some {l : List ℕ} {a : ℕ} (h : l.getLast? = some a) : a ∈ l := by
  rw [List.getLast?_eq_getElem?] at h
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h
  exact List.mem_iff_getElem.mpr ⟨l.length - 1, hlt, heq⟩

private lemma eq_leaf_of_size_eq_one {u : PlaneTree} (hu : u.size = 1) : u = PlaneTree.leaf := by
  cases u using PlaneTree.casesOn with
  | node us =>
    cases us with
    | nil => rfl
    | cons s ss =>
      simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at hu
      have hspos := PlaneTree.size_pos s
      omega

private theorem contour_injective_aux (N : ℕ) :
    ∀ t u : PlaneTree, t.size ≤ N → t.contour = u.contour → t = u := by
  induction N with
  | zero =>
    intro t u ht _
    have := PlaneTree.size_pos t
    omega
  | succ N ih =>
    intro t u ht h
    have hsize : t.size = u.size := by
      have hlen : t.contour.length = u.contour.length := by rw [h]
      rw [PlaneTree.length_contour, PlaneTree.length_contour] at hlen
      have htpos := PlaneTree.size_pos t
      have hupos := PlaneTree.size_pos u
      omega
    cases t using PlaneTree.casesOn with
    | node ts =>
      cases ts with
      | nil =>
        have hu : u.size = 1 := by rw [← hsize]; simp
        rw [eq_leaf_of_size_eq_one hu]
        rfl
      | cons s ss =>
        cases u using PlaneTree.casesOn with
        | node us =>
          cases us with
          | nil =>
            have hu1 : (PlaneTree.node (s :: ss)).size = 1 := by
              rw [hsize, PlaneTree.size_node]
              simp
            have hs_pos := PlaneTree.size_pos s
            simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at hu1
            omega
          | cons s' ss' =>
            have h' : 0 :: (s.contour.map Nat.succ ++ (PlaneTree.node ss).contour) =
                0 :: (s'.contour.map Nat.succ ++ (PlaneTree.node ss').contour) := by
              rw [← contour_node_cons, ← contour_node_cons, h]
            have hcons := (List.cons.inj h').2
            have hdec := eq_of_cons_map_succ_append_eq (PlaneTree.head?_contour (PlaneTree.node ss))
              (PlaneTree.head?_contour (PlaneTree.node ss')) hcons
            have hs_le : s.size ≤ N := by
              have hs_pos := PlaneTree.size_pos s
              simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
              omega
            have hss_le : (PlaneTree.node ss).size ≤ N := by
              simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht ⊢
              have hs_pos := PlaneTree.size_pos s
              omega
            have hs_eq : s = s' := ih s s' hs_le hdec.1
            have hss_eq : PlaneTree.node ss = PlaneTree.node ss' :=
              ih (PlaneTree.node ss) (PlaneTree.node ss') hss_le hdec.2
            have hss_list : ss = ss' := PlaneTree.node_inj.mp hss_eq
            rw [hs_eq, hss_list]

private theorem contour_injective : Function.Injective PlaneTree.contour := by
  intro t u h
  exact contour_injective_aux t.size t u le_rfl h

private theorem exists_contour_eq_of_path_aux (N : ℕ) :
    ∀ l : List ℕ, l.length ≤ N → l.head? = some 0 → l.getLast? = some 0 →
      l.IsChain contourStep → ∃ t : PlaneTree, t.contour = l := by
  induction N with
  | zero =>
    intro l hlen hhead
    cases l with
    | nil => simp at hhead
    | cons _ _ => simp at hlen
  | succ N ih =>
    intro l hlen hhead hlast hchain
    by_cases hl : l = [0]
    · subst hl
      exact ⟨PlaneTree.leaf, by simp⟩
    · cases l with
      | nil => simp at hhead
      | cons x l' =>
        have hx : x = 0 := by simpa using hhead
        subst hx
        have hl'_ne : l' ≠ [] := by
          intro h; exact hl (by simp [h])
        cases l' with
        | nil => exact absurd rfl hl'_ne
        | cons y l'' =>
          have hstep0 : contourStep 0 y := by
            rcases (List.isChain_cons_iff contourStep 0 (y :: l'')).mp hchain with
                hnil | ⟨z, l'', hR, _, heq⟩
            · simp at hnil
            · have hz : y = z := (List.cons.inj heq).1
              have hR' : contourStep 0 y := by
                rw [hz]
                exact hR
              exact hR'
          have hy : y = 1 := by rcases hstep0 with h | h <;> omega
          subst y
          have hlast_tail : (1 :: l'').getLast? = some 0 := by
            simpa [List.getLast?_cons_cons] using hlast
          have hchain_tail : (1 :: l'').IsChain contourStep := by
            simpa using hchain.tail
          have hmem : 0 ∈ (1 :: l'') := mem_of_getLast?_eq_some hlast_tail
          obtain ⟨m0, hm0_lt, hm0_eq⟩ := List.mem_iff_getElem.mp hmem
          have hex : ∃ m : ℕ, (1 :: l'')[m]? = some 0 :=
            ⟨m0, by rw [List.getElem?_eq_getElem hm0_lt, hm0_eq]⟩
          let m := Nat.find hex
          have hm_get : (1 :: l'')[m]? = some 0 := Nat.find_spec hex
          have hm_lt : m < (1 :: l'').length := (List.getElem?_eq_some_iff.mp hm_get).1
          have hm_eq : (1 :: l'')[m] = 0 := (List.getElem?_eq_some_iff.mp hm_get).2
          have hm_min : ∀ j, j < m → (1 :: l'')[j]? ≠ some 0 := by
            intro j hj h
            have hle : m ≤ j := Nat.find_min' hex h
            omega
          have hm_pos : 1 ≤ m := by
            by_contra h
            have hm0 : m = 0 := by omega
            have hget0 : (1 :: l'')[m]? = some 0 := hm_get
            rw [hm0] at hget0
            simp at hget0
          let c : List ℕ := ((1 :: l'').take m).map (fun z => z - 1)
          let d : List ℕ := (1 :: l'').drop m
          have hm_le : m ≤ (1 :: l'').length := by omega
          have hc_len : c.length = m := by
            simp only [c, List.length_map, List.length_take, min_eq_left hm_le]
          have hd_len : d.length = (1 :: l'').length - m := by
            simp only [d, List.length_drop]
          have hpos : ∀ j (hj : j < m), 1 ≤ (1 :: l'')[j]'(by omega) := by
            intro j hj
            by_contra hlt
            have h0 : (1 :: l'')[j]'(by omega) = 0 := by omega
            have hj_lt : j < (1 :: l'').length := by omega
            have hget : (1 :: l'')[j]? = some 0 := by
              rw [List.getElem?_eq_getElem hj_lt, h0]
            exact hm_min j hj hget
          have hprev : (1 :: l'')[m - 1]'(by omega) = 1 := by
            have hstep : contourStep ((1 :: l'')[m - 1]'(by omega)) ((1 :: l'')[m]'(by omega)) := by
              have hc := (List.isChain_iff_getElem.mp hchain_tail) (m - 1) (by omega)
              simpa [show m - 1 + 1 = m by omega] using hc
            have hm_eq' : (1 :: l'')[m]'(by omega) = 0 := hm_eq
            rw [hm_eq'] at hstep
            rcases hstep with h | h <;> omega
          have hmap : c.map Nat.succ = (1 :: l'').take m := by
            apply List.ext_getElem
            · simp only [c, List.length_map, List.length_take, min_eq_left hm_le]
            · intro j hj1 hj2
              simp only [c, List.getElem_map, List.getElem_take]
              have hj : j < m := by
                simp only [c, List.length_map, List.length_take, min_eq_left hm_le] at hj1
                exact hj1
              have := hpos j hj
              omega
          have hreconstruct : 0 :: (c.map Nat.succ ++ d) = 0 :: 1 :: l'' := by
            rw [hmap]
            simp only [d, List.take_append_drop]
          have hc_head : c.head? = some 0 := by
            rw [List.head?_eq_getElem?]
            have hm0 : 0 < m := by omega
            simp only [c, List.getElem?_map, List.getElem?_take]
            rw [ite_eq_left hm0]
            simp
          have hc_last : c.getLast? = some 0 := by
            rw [List.getLast?_eq_getElem?, hc_len]
            have hm1 : m - 1 < m := by omega
            have hlt : m - 1 < (1 :: l'').length := by omega
            simp only [c, List.getElem?_map, List.getElem?_take]
            rw [ite_eq_left hm1]
            rw [List.getElem?_eq_getElem hlt, hprev]
            simp
          have hc_chain : c.IsChain contourStep := by
            rw [List.isChain_iff_getElem]
            intro j hj
            have hj1 : j + 1 < m := by rw [hc_len] at hj; exact hj
            have hj0 : j < m := by omega
            have hstep0 : contourStep ((1 :: l'')[j]'(by omega)) ((1 :: l'')[j + 1]'(by omega)) :=
                by
              have hc := (List.isChain_iff_getElem.mp hchain_tail) j (by omega)
              simpa using hc
            simp only [c, List.getElem_map, List.getElem_take]
            have hp0 := hpos j hj0
            have hp1 := hpos (j + 1) hj1
            rcases hstep0 with h | h <;> omega
          have hd_head : d.head? = some 0 := by
            rw [List.head?_eq_getElem?]
            simp only [d, List.getElem?_drop, Nat.add_zero]
            rw [List.getElem?_eq_getElem hm_lt]
            have hm_eq' : (1 :: l'')[m]'(by omega) = 0 := hm_eq
            rw [hm_eq']
          have hd_last : d.getLast? = some 0 := by
            have hsplit : (1 :: l'').take m ++ d = 1 :: l'' := by
              simp only [d, List.take_append_drop]
            have hd_ne : d ≠ [] := by
              intro hd0
              have hlen0 : d.length = 0 := by rw [hd0]; rfl
              rw [hd_len] at hlen0
              omega
            have hlast_eq : ((1 :: l'').take m ++ d).getLast? = d.getLast? :=
              List.getLast?_append_of_ne_nil _ hd_ne
            rw [hsplit, hlast_tail] at hlast_eq
            exact hlast_eq.symm
          have hd_chain : d.IsChain contourStep := List.IsChain.drop hchain_tail m
          have hc_le : c.length ≤ N := by
            rw [hc_len]
            have h1 : (1 :: l'').length + 1 ≤ N + 1 := by simpa using hlen
            omega
          have hd_le : d.length ≤ N := by
            rw [hd_len]
            have h1 : (1 :: l'').length + 1 ≤ N + 1 := by simpa using hlen
            omega
          obtain ⟨t, ht⟩ := ih c hc_le hc_head hc_last hc_chain
          obtain ⟨u, hu⟩ := ih d hd_le hd_head hd_last hd_chain
          refine ⟨PlaneTree.node (t :: u.children), ?_⟩
          rw [contour_node_cons, PlaneTree.node_children, ht, hu, hreconstruct]

private theorem exists_contour_eq_of_path (l : List ℕ) (hl : l.head? = some 0)
    (hl' : l.getLast? = some 0) (hc : l.IsChain contourStep) :
    ∃ t : PlaneTree, t.contour = l :=
  exists_contour_eq_of_path_aux l.length l le_rfl hl hl' hc

/-- The contour is a bijection from the plane trees with `n` edges to the nonnegative paths
of length `2 n` from `0` to `0`. -/
theorem bijOn_contour (n : ℕ) :
    Set.BijOn PlaneTree.contour {t | t.size = n + 1}
      {l : List ℕ | l.length = 2 * n + 1 ∧ l.head? = some 0 ∧ l.getLast? = some 0 ∧
        l.IsChain fun a b => a + 1 = b ∨ b + 1 = a} := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    refine ⟨?_, PlaneTree.head?_contour t, PlaneTree.getLast?_contour t,
        PlaneTree.isChain_contour t⟩
    rw [PlaneTree.length_contour, ht]
    simp
  · intro t _ u _ h
    exact contour_injective h
  · intro l hl
    simp only [Set.mem_ofPred_eq] at hl
    obtain ⟨hlen, hhead, hlast, hchain⟩ := hl
    obtain ⟨t, ht⟩ := exists_contour_eq_of_path l hhead hlast hchain
    refine ⟨t, ?_, ht⟩
    simp only [Set.mem_ofPred_eq]
    have hlen_t : t.contour.length = l.length := by rw [ht]
    rw [PlaneTree.length_contour] at hlen_t
    have hpos := PlaneTree.size_pos t
    omega

/-- The contour of a plane tree with `n` edges, with heights divided by `√(2 n)`. -/
noncomputable def scaledContour (n : ℕ) (t : PlaneTreeWithEdges n) : C(I, ℝ) :=
  (√(2 * n))⁻¹ • t.1.contourFunction

private lemma drop_eq_singleton_of_length_succ {l : List ℕ} {i : ℕ}
    (hlen : l.length = i + 1) : l.drop i = [l[i]'(by omega)] := by
  have hi : i < l.length := by omega
  rw [List.drop_eq_getElem_cons hi]
  have hnil : l.drop (i + 1) = [] := by
    apply List.drop_eq_nil_iff.mpr
    omega
  rw [hnil]

private lemma eq_cons_drop_one {l : List ℕ} {a : ℕ} (h : l.head? = some a) :
    a :: l.drop 1 = l := by
  cases l with
  | nil => simp at h
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp

private lemma getLast?_append_drop_one {l₁ l₂ : List ℕ} {x y : ℕ}
    (h₁ : l₁.getLast? = some x) (h₂h : l₂.head? = some x) (h₂l : l₂.getLast? = some y) :
    (l₁ ++ l₂.drop 1).getLast? = some y := by
  cases l₂ with
  | nil => simp at h₂h
  | cons z rest =>
    simp only [List.head?_cons, Option.some.injEq] at h₂h
    subst h₂h
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h₂l
      subst h₂l
      simp [h₁]
    | cons w rest' =>
      have hdrop_last : ((z :: w :: rest').drop 1).getLast? = (z :: w :: rest').getLast? := by
        simp [List.getLast?_cons_cons]
      rw [List.getLast?_append, hdrop_last, h₂l]
      simp

private lemma isChain_append_drop_one {l₁ l₂ : List ℕ} {x : ℕ}
    (h₁ : l₁.IsChain contourStep) (h₂ : l₂.IsChain contourStep)
    (hl₁ : l₁.getLast? = some x) (hl₂ : l₂.head? = some x) :
    (l₁ ++ l₂.drop 1).IsChain contourStep := by
  cases l₂ with
  | nil => simp at hl₂
  | cons z rest =>
    simp only [List.head?_cons, Option.some.injEq] at hl₂
    have hz : z = x := hl₂
    cases rest with
    | nil => simpa using h₁
    | cons w rest' =>
      have hstep : contourStep x w := by
        have hc := (List.isChain_cons_iff contourStep z (w :: rest')).mp h₂
        rcases hc with hnil | ⟨y, l', hR, _, heq⟩
        · simp at hnil
        · have hy : w = y := (List.cons.inj heq).1
          have hR' : contourStep z w := by rw [hy]; exact hR
          rw [← hz]
          exact hR'
      have htail : (w :: rest').IsChain contourStep := h₂.tail
      apply List.IsChain.append h₁ htail
      intro u hu v hv
      simp [hl₁] at hu
      subst hu
      simp at hv
      subst hv
      exact hstep

private lemma getElem?_of_take_eq {l p : List ℕ} {i a : ℕ} (h : l.take (i + 1) = p)
    (hp_len : p.length = i + 1) (hp_last : p.getLast? = some a) : l[i]? = some a := by
  have h1 : (l.take (i + 1))[i]? = some a := by
    rw [h, ← hp_last, List.getLast?_eq_getElem?, hp_len]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
  rw [List.getElem?_take] at h1
  rw [ite_eq_left (by omega : i < i + 1)] at h1
  exact h1

private lemma getElem?_of_drop_eq {l r : List ℕ} {j b : ℕ} (h : l.drop j = r)
    (hr_head : r.head? = some b) : l[j]? = some b := by
  have h1 : (l.drop j).head? = some b := by rw [h, hr_head]
  rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero] at h1
  exact h1

private lemma take_drop_reconstruct (l : List ℕ) (i j : ℕ) (hij : i ≤ j)
    (hl : j < l.length) :
    l.take (i + 1) ++ ((l.drop i).take (j - i + 1)).drop 1 ++ (l.drop j).drop 1 = l := by
  set q := (l.drop i).take (j - i + 1) with hq
  have hq_len : q.length = j - i + 1 := by
    rw [hq, List.length_take, List.length_drop]
    rw [min_eq_left (by omega)]
  have hq_pos : 1 ≤ q.length := by omega
  have hsplit : l.drop i = q ++ l.drop (j + 1) := by
    rw [hq]
    have hdt := List.drop_take_append_drop l i (j - i + 1)
    rw [show i + (j - i + 1) = j + 1 by omega] at hdt
    exact hdt.symm
  have h2 : l.drop (i + 1) = (l.drop i).drop 1 := by
    rw [List.drop_drop]
  have h3 : (l.drop i).drop 1 = q.drop 1 ++ l.drop (j + 1) := by
    rw [hsplit, List.drop_append_of_le_length hq_pos]
  have h4 : l.drop (j + 1) = (l.drop j).drop 1 := by
    rw [List.drop_drop]
  have hmain : q.drop 1 ++ (l.drop j).drop 1 = l.drop (i + 1) := by
    rw [← h4, ← h3, h2]
  calc
    l.take (i + 1) ++ q.drop 1 ++ (l.drop j).drop 1
        = l.take (i + 1) ++ (q.drop 1 ++ (l.drop j).drop 1) := List.append_assoc _ _ _
    _ = l.take (i + 1) ++ l.drop (i + 1) := by rw [hmain]
    _ = l := List.take_append_drop (i + 1) l

private lemma take_reconstruct_of_triple {p q r : List ℕ} {i : ℕ}
    (hp : p.length = i + 1) :
    (p ++ (q.drop 1 ++ r.drop 1)).take (i + 1) = p := by
  rw [List.take_append_of_le_length (by omega : i + 1 ≤ p.length), ← hp, List.take_length]

private lemma extract_q_of_triple {p q r : List ℕ} {i j a : ℕ}
    (hp : p.length = i + 1) (hq : q.length = j - i + 1)
    (hp_last : p.getLast? = some a) (hq_head : q.head? = some a) :
    ((p ++ (q.drop 1 ++ r.drop 1)).drop i).take (j - i + 1) = q := by
  have hp_drop : p.drop i = [a] := by
    have h := drop_eq_singleton_of_length_succ hp
    rw [h]
    have hp_elem : p[i]'(by omega) = a := by
      have hlast := hp_last
      rw [List.getLast?_eq_getElem?] at hlast
      have hlen : p.length - 1 = i := by omega
      rw [hlen] at hlast
      exact (List.getElem?_eq_some_iff.mp hlast).choose_spec
    simp [hp_elem]
  have hdrop_i : (p ++ (q.drop 1 ++ r.drop 1)).drop i =
      p.drop i ++ (q.drop 1 ++ r.drop 1) := by
    apply List.drop_append_of_le_length
    omega
  rw [hdrop_i, hp_drop]
  rw [List.singleton_append]
  rw [show j - i + 1 = (j - i) + 1 by omega, List.take_succ_cons]
  have hq_drop_len : (q.drop 1).length = j - i := by
    rw [List.length_drop, hq]
    omega
  have htake_rest : (q.drop 1 ++ r.drop 1).take (j - i) = q.drop 1 := by
    rw [List.take_append_of_le_length (by omega : j - i ≤ (q.drop 1).length)]
    exact List.take_of_length_le (by omega : (q.drop 1).length ≤ j - i)
  rw [htake_rest, eq_cons_drop_one hq_head]

private lemma drop_reconstruct_of_triple {p q r : List ℕ} {i j a b : ℕ}
    (hp : p.length = i + 1) (hq : q.length = j - i + 1)
    (hp_last : p.getLast? = some a) (hq_head : q.head? = some a)
    (hq_last : q.getLast? = some b) (hr_head : r.head? = some b)
    (hij : i ≤ j) :
    (p ++ (q.drop 1 ++ r.drop 1)).drop j = r := by
  have hp_drop : p.drop i = [a] := by
    have h := drop_eq_singleton_of_length_succ hp
    rw [h]
    have hp_elem : p[i]'(by omega) = a := by
      have hlast := hp_last
      rw [List.getLast?_eq_getElem?] at hlast
      have hlen : p.length - 1 = i := by omega
      rw [hlen] at hlast
      exact (List.getElem?_eq_some_iff.mp hlast).choose_spec
    simp [hp_elem]
  have hdrop_i : (p ++ (q.drop 1 ++ r.drop 1)).drop i =
      p.drop i ++ (q.drop 1 ++ r.drop 1) := by
    apply List.drop_append_of_le_length
    omega
  have hdrop_j : (p ++ (q.drop 1 ++ r.drop 1)).drop j =
      ((p ++ (q.drop 1 ++ r.drop 1)).drop i).drop (j - i) := by
    rw [List.drop_drop, show i + (j - i) = j by omega]
  rw [hdrop_j, hdrop_i, hp_drop]
  have hq_eq : [a] ++ q.drop 1 = q := by
    rw [List.singleton_append]
    exact eq_cons_drop_one hq_head
  rw [← List.append_assoc, hq_eq]
  rw [List.drop_append_of_le_length (by omega : j - i ≤ q.length)]
  have hq_drop : q.drop (j - i) = [b] := by
    have h := drop_eq_singleton_of_length_succ (l := q) (i := j - i) (by omega)
    rw [h]
    have hq_elem : q[j - i]'(by omega) = b := by
      have hlast := hq_last
      rw [List.getLast?_eq_getElem?] at hlast
      have hlen : q.length - 1 = j - i := by omega
      rw [hlen] at hlast
      exact (List.getElem?_eq_some_iff.mp hlast).choose_spec
    simp [hq_elem]
  rw [hq_drop, List.singleton_append, eq_cons_drop_one hr_head]

private abbrev PathList (k a b : ℕ) : Type :=
  {l : List ℕ // l.length = k + 1 ∧ l.head? = some a ∧ l.getLast? = some b ∧
    l.IsChain contourStep}

private lemma path_mem_le_of_isChain {l : List ℕ} {a : ℕ} (hhead : l.head? = some a)
    (hchain : l.IsChain contourStep) :
    ∀ (i : ℕ) (hi : i < l.length), l[i] ≤ a + i := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h0 : l[0] = a := by
      cases l with
      | nil => simp at hi
      | cons x xs => simpa using hhead
    simp [h0]
  | succ i ih =>
    intro hi
    have hi_prev : i < l.length := by omega
    have hstep : contourStep l[i] l[i + 1] := (List.isChain_iff_getElem.mp hchain) i hi
    have hih := ih hi_prev
    rcases hstep with h | h <;> omega

private instance finite_pathList (k a b : ℕ) : Finite (PathList k a b) := by
  classical
  let f : PathList k a b → (Fin (k + 1) → Fin (a + k + 1)) := fun p i =>
    ⟨p.1[i.1]'(by rw [p.2.1]; exact i.2),
     by
       have hle := path_mem_le_of_isChain p.2.2.1 p.2.2.2.2 i.1 (by rw [p.2.1]; exact i.2)
       omega⟩
  refine Finite.of_injective f ?_
  intro p q hpq
  apply Subtype.ext
  apply List.ext_getElem
  · rw [p.2.1, q.2.1]
  · intro i hi1 hi2
    have h := congrFun hpq ⟨i, by omega⟩
    exact congrArg Fin.val h

private def pathListZeroTo (k b : ℕ) (p : PathList (k + 1) 0 b) : PathList k 1 b := by
  rcases p with ⟨l, hlen, hhead, hlast, hchain⟩
  cases l with
  | nil => simp at hhead
  | cons x t =>
    have hx : x = 0 := by simpa using hhead
    subst hx
    have htlen : t.length = k + 1 := by simpa using hlen
    cases t with
    | nil => simp at htlen
    | cons y t' =>
      have htlast : (y :: t').getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hlast
      have hse : contourStep 0 y := by
        rcases (List.isChain_cons_iff contourStep 0 (y :: t')).mp hchain with
            hnil | ⟨z, l', hR, _, heq⟩
        · simp at hnil
        · have hz : y = z := (List.cons.inj heq).1
          have hR' : contourStep 0 y := by rw [hz]; exact hR
          exact hR'
      have hy : y = 1 := by rcases hse with h | h <;> omega
      have hthead : (y :: t').head? = some 1 := by simp [hy]
      have htchain : (y :: t').IsChain contourStep := by simpa using hchain.tail
      exact ⟨y :: t', htlen, hthead, htlast, htchain⟩

private def pathListZeroInv (k b : ℕ) (q : PathList k 1 b) : PathList (k + 1) 0 b := by
  rcases q with ⟨t, htlen, hthead, hlast, hchain⟩
  cases t with
  | nil => simp at htlen
  | cons y t' =>
    have htlast' : (0 :: y :: t').getLast? = some b := by
      simpa [List.getLast?_cons_cons] using hlast
    have hchain0 : (0 :: y :: t').IsChain contourStep := by
      apply List.IsChain.cons hchain
      intro z hz
      have hy : y = 1 := by simpa using hthead
      have h : y = z := by simpa using hz
      have hz' : z = 1 := by omega
      rw [hz']
      exact Or.inl rfl
    exact ⟨0 :: y :: t', by simp [htlen], rfl, htlast', hchain0⟩

private def pathListEquivZero (k b : ℕ) : PathList (k + 1) 0 b ≃ PathList k 1 b where
  toFun := pathListZeroTo k b
  invFun := pathListZeroInv k b
  left_inv := by
    rintro ⟨l, hlen, hhead, hlast, hchain⟩
    cases l with
    | nil => simp at hhead
    | cons x t =>
      have hx : x = 0 := by simpa using hhead
      subst hx
      cases t with
      | nil => simp at hlen
      | cons y t' =>
        simp [pathListZeroTo, pathListZeroInv]
  right_inv := by
    rintro ⟨t, htlen, hthead, hlast, hchain⟩
    cases t with
    | nil => simp at htlen
    | cons y t' =>
      simp [pathListZeroTo, pathListZeroInv]

private def pathListSuccTo (k a' b : ℕ) (p : PathList (k + 1) (a' + 1) b) :
    PathList k (a' + 2) b ⊕ PathList k a' b := by
  rcases p with ⟨l, hlen, hhead, hlast, hchain⟩
  cases l with
  | nil => simp at hhead
  | cons x t =>
    have hx : x = a' + 1 := by simpa using hhead
    subst hx
    have htlen : t.length = k + 1 := by simpa using hlen
    cases t with
    | nil => simp at htlen
    | cons y t' =>
      have htlast : (y :: t').getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hlast
      have htchain : (y :: t').IsChain contourStep := by simpa using hchain.tail
      have hse : contourStep (a' + 1) y := by
        rcases (List.isChain_cons_iff contourStep (a' + 1) (y :: t')).mp hchain with
            hnil | ⟨z, l', hR, _, heq⟩
        · simp at hnil
        · have hz : y = z := (List.cons.inj heq).1
          have hR' : contourStep (a' + 1) y := by rw [hz]; exact hR
          exact hR'
      by_cases hy : y = a' + 2
      · refine Sum.inl ⟨y :: t', htlen, ?_, htlast, htchain⟩
        simp [hy]
      · have hy' : y = a' := by rcases hse with h | h <;> omega
        refine Sum.inr ⟨y :: t', htlen, ?_, htlast, htchain⟩
        simp [hy']

private def pathListSuccInv (k a' b : ℕ) :
    PathList k (a' + 2) b ⊕ PathList k a' b → PathList (k + 1) (a' + 1) b := by
  rintro (p | p)
  · rcases p with ⟨t, htlen, hthead, hlast, hchain⟩
    cases t with
    | nil => simp at htlen
    | cons y t' =>
      have htlast' : ((a' + 1) :: y :: t').getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hlast
      have hchain' : ((a' + 1) :: y :: t').IsChain contourStep := by
        apply List.IsChain.cons hchain
        intro z hz
        have hy : y = a' + 2 := by simpa using hthead
        have h : y = z := by simpa using hz
        have hz' : z = a' + 2 := by omega
        rw [hz']
        exact Or.inl rfl
      exact ⟨(a' + 1) :: y :: t', by simp [htlen], rfl, htlast', hchain'⟩
  · rcases p with ⟨t, htlen, hthead, hlast, hchain⟩
    cases t with
    | nil => simp at htlen
    | cons y t' =>
      have htlast' : ((a' + 1) :: y :: t').getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hlast
      have hchain' : ((a' + 1) :: y :: t').IsChain contourStep := by
        apply List.IsChain.cons hchain
        intro z hz
        have hy : y = a' := by simpa using hthead
        have h : y = z := by simpa using hz
        have hz' : z = a' := by omega
        rw [hz']
        exact Or.inr rfl
      exact ⟨(a' + 1) :: y :: t', by simp [htlen], rfl, htlast', hchain'⟩

private def pathListEquivSucc (k a' b : ℕ) :
    PathList (k + 1) (a' + 1) b ≃ PathList k (a' + 2) b ⊕ PathList k a' b where
  toFun := pathListSuccTo k a' b
  invFun := pathListSuccInv k a' b
  left_inv := by
    rintro ⟨l, hlen, hhead, hlast, hchain⟩
    cases l with
    | nil => simp at hhead
    | cons x t =>
      have hx : x = a' + 1 := by simpa using hhead
      subst hx
      cases t with
      | nil => simp at hlen
      | cons y t' =>
        by_cases hy : y = a' + 2
        · simp [pathListSuccTo, pathListSuccInv, hy]
        · simp [pathListSuccTo, pathListSuccInv, hy]
  right_inv := by
    rintro (⟨t, htlen, hthead, hlast, hchain⟩ | ⟨t, htlen, hthead, hlast, hchain⟩)
    · cases t with
      | nil => simp at htlen
      | cons y t' =>
        have hy : y = a' + 2 := by simpa using hthead
        simp [pathListSuccTo, pathListSuccInv, hy]
    · cases t with
      | nil => simp at htlen
      | cons y t' =>
        have hy : y = a' := by simpa using hthead
        have hyne : y ≠ a' + 2 := by omega
        simp [pathListSuccTo, pathListSuccInv, hyne]

private lemma pathList_zero_eq {a b : ℕ} (p : PathList 0 a b) : a = b := by
  rcases p with ⟨l, hlen, hhead, hlast, hchain⟩
  change l.length = 1 at hlen
  cases l with
  | nil => simp at hlen
  | cons x xs =>
    have hx1 : x = a := by simpa using hhead
    have hx2 : x = b := by
      have hxs : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys =>
          simp only [List.length_cons] at hlen
          omega
      rw [hxs] at hlast
      simpa using hlast
    exact hx1.symm.trans hx2

private lemma pathList_zero_val {a : ℕ} (p : PathList 0 a a) : p.1 = [a] := by
  rcases p with ⟨l, hlen, hhead, hlast, hchain⟩
  change l = [a]
  cases l with
  | nil => simp at hlen
  | cons x xs =>
    have hx : x = a := by simpa using hhead
    have hxs : xs = [] := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        simp only [List.length_cons] at hlen
        omega
    rw [hx, hxs]

private theorem card_pathList (k : ℕ) : ∀ a b : ℕ, Nat.card (PathList k a b) = pathCount k a b := by
  induction k with
  | zero =>
    intro a b
    by_cases hab : a = b
    · subst hab
      have hsub : Subsingleton (PathList 0 a a) := by
        refine ⟨fun p q => Subtype.ext ?_⟩
        rw [pathList_zero_val p, pathList_zero_val q]
      have hne : Nonempty (PathList 0 a a) := ⟨⟨[a], by simp⟩⟩
      rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩]
      simp [pathCount]
    · have hempty : IsEmpty (PathList 0 a b) :=
        ⟨fun p => hab (pathList_zero_eq p)⟩
      let hfin : Fintype (PathList 0 a b) := Fintype.ofFinite (PathList 0 a b)
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff.mpr hempty]
      simp [pathCount, hab]
  | succ k ih =>
    intro a b
    cases a with
    | zero =>
      rw [Nat.card_congr (pathListEquivZero k b), ih 1 b]
      rfl
    | succ a' =>
      rw [Nat.card_congr (pathListEquivSucc k a' b), Nat.card_sum, ih (a' + 2) b, ih a' b]
      rfl

private abbrev ContourPaths (n : ℕ) : Type :=
  {l : List ℕ // l.length = 2 * n + 1 ∧ l.head? = some 0 ∧ l.getLast? = some 0 ∧
    l.IsChain contourStep}

private noncomputable def contourEquiv (n : ℕ) : PlaneTreeWithEdges n ≃ ContourPaths n :=
  Equiv.ofBijective (fun t : PlaneTreeWithEdges n =>
    ⟨t.1.contour, by
      have hlen : t.1.contour.length = 2 * n + 1 := by
        rw [PlaneTree.length_contour, t.2]
        simp
      exact ⟨hlen, PlaneTree.head?_contour t.1, PlaneTree.getLast?_contour t.1,
        PlaneTree.isChain_contour t.1⟩⟩) (by
    constructor
    · intro t u h
      apply Subtype.ext
      exact (bijOn_contour n).2.1 t.2 u.2 (congrArg Subtype.val h)
    · intro l
      obtain ⟨t, ht, hcont⟩ := (bijOn_contour n).2.2 l.2
      exact ⟨⟨t, ht⟩, Subtype.ext hcont⟩)

private lemma contourEquiv_val (n : ℕ) (t : PlaneTreeWithEdges n) :
    (contourEquiv n t).1 = t.1.contour := rfl

private abbrev ContourPathsAt (n i j a b : ℕ) : Type :=
  {l : ContourPaths n // l.1[i]? = some a ∧ l.1[j]? = some b}

private abbrev PathTriple (n i j a b : ℕ) : Type :=
  PathList i 0 a × (PathList (j - i) a b × PathList (2 * n - j) b 0)

private def contourPathsAtToTriple {n i j a b : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n)
    (l : ContourPathsAt n i j a b) : PathTriple n i j a b := by
  rcases l with ⟨⟨xs, hlen, hhead, hlast, hchain⟩, hi, hj'⟩
  have hlen' : xs.length = 2 * n + 1 := hlen
  let p : List ℕ := xs.take (i + 1)
  let q : List ℕ := (xs.drop i).take (j - i + 1)
  let r : List ℕ := xs.drop j
  have hp_len : p.length = i + 1 := by
    simp only [p, List.length_take, hlen']
    rw [min_eq_left (by omega)]
  have hq_len : q.length = j - i + 1 := by
    simp only [q, List.length_take, List.length_drop, hlen']
    rw [min_eq_left (by omega)]
  have hr_len : r.length = 2 * n - j + 1 := by
    simp only [r, List.length_drop, hlen']
    omega
  have hp_head : p.head? = some 0 := by
    rw [List.head?_eq_getElem?]
    simp only [p, List.getElem?_take]
    have h1 : 0 < i + 1 := by omega
    rw [ite_eq_left h1]
    rw [← List.head?_eq_getElem?]
    exact hhead
  have hp_last : p.getLast? = some a := by
    rw [List.getLast?_eq_getElem?, hp_len]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    simp only [p, List.getElem?_take]
    have h1 : i < i + 1 := by omega
    rw [ite_eq_left h1]
    exact hi
  have hp_chain : p.IsChain contourStep := List.IsChain.take hchain (i + 1)
  have hq_head : q.head? = some a := by
    rw [List.head?_eq_getElem?]
    simp only [q, List.getElem?_take, List.getElem?_drop]
    have h1 : 0 < j - i + 1 := by omega
    rw [ite_eq_left h1]
    simpa using hi
  have hq_last : q.getLast? = some b := by
    rw [List.getLast?_eq_getElem?, hq_len]
    have hqidx : j - i + 1 - 1 = j - i := by omega
    rw [hqidx]
    simp only [q, List.getElem?_take, List.getElem?_drop]
    have h1 : j - i < j - i + 1 := by omega
    rw [ite_eq_left h1]
    have hidx : i + (j - i) = j := by omega
    rw [hidx]
    exact hj'
  have hq_chain : q.IsChain contourStep :=
      List.IsChain.take (List.IsChain.drop hchain i) (j - i + 1)
  have hr_head : r.head? = some b := by
    rw [List.head?_eq_getElem?]
    simp only [r, List.getElem?_drop]
    simpa using hj'
  have hr_last : r.getLast? = some 0 := by
    rw [List.getLast?_eq_getElem?, hr_len]
    simp only [r, List.getElem?_drop]
    have hsub : 2 * n - j + 1 - 1 = 2 * n - j := by omega
    rw [hsub]
    have hidx : j + (2 * n - j) = 2 * n := by omega
    rw [hidx]
    have h2n : 2 * n = xs.length - 1 := by omega
    rw [h2n, ← List.getLast?_eq_getElem?]
    exact hlast
  have hr_chain : r.IsChain contourStep := List.IsChain.drop hchain j
  exact (⟨p, hp_len, hp_head, hp_last, hp_chain⟩,
    ⟨q, hq_len, hq_head, hq_last, hq_chain⟩,
    ⟨r, hr_len, hr_head, hr_last, hr_chain⟩)

private def tripleToContourPathsAt {n i j a b : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n)
    (p : PathList i 0 a) (q : PathList (j - i) a b) (r : PathList (2 * n - j) b 0) :
    ContourPathsAt n i j a b := by
  let xs : List ℕ := p.1 ++ (q.1.drop 1 ++ r.1.drop 1)
  have hq_drop_len : (q.1.drop 1).length = j - i := by
    simp only [List.length_drop, q.2.1]
    omega
  have hr_drop_len : (r.1.drop 1).length = 2 * n - j := by
    simp only [List.length_drop, r.2.1]
    omega
  have hlen : xs.length = 2 * n + 1 := by
    simp only [xs, List.length_append, p.2.1, hq_drop_len, hr_drop_len]
    omega
  have hhead : xs.head? = some 0 := by
    simp only [xs, List.head?_append, p.2.2.1, Option.some_or]
  have hpre_last : (p.1 ++ q.1.drop 1).getLast? = some b :=
    getLast?_append_drop_one p.2.2.2.1 q.2.2.1 q.2.2.2.1
  have hlast : xs.getLast? = some 0 := by
    dsimp only [xs]
    rw [← List.append_assoc]
    exact getLast?_append_drop_one hpre_last r.2.2.1 r.2.2.2.1
  have hpre_chain : (p.1 ++ q.1.drop 1).IsChain contourStep :=
    isChain_append_drop_one p.2.2.2.2 q.2.2.2.2 p.2.2.2.1 q.2.2.1
  have hchain : xs.IsChain contourStep := by
    dsimp only [xs]
    rw [← List.append_assoc]
    exact isChain_append_drop_one hpre_chain r.2.2.2.2 hpre_last r.2.2.1
  have htake : xs.take (i + 1) = p.1 := by
    dsimp only [xs]
    exact take_reconstruct_of_triple p.2.1
  have hr_extract : xs.drop j = r.1 := by
    dsimp only [xs]
    exact drop_reconstruct_of_triple p.2.1 q.2.1 p.2.2.2.1 q.2.2.1 q.2.2.2.1 r.2.2.1 hij
  have hxi : xs[i]? = some a := getElem?_of_take_eq htake p.2.1 p.2.2.2.1
  have hxj : xs[j]? = some b := getElem?_of_drop_eq hr_extract r.2.2.1
  exact ⟨⟨xs, hlen, hhead, hlast, hchain⟩, hxi, hxj⟩

private noncomputable def contourPathsAtEquivTriple {n i j a b : ℕ} (hij : i ≤ j)
    (hj : j ≤ 2 * n) : ContourPathsAt n i j a b ≃ PathTriple n i j a b where
  toFun := contourPathsAtToTriple hij hj
  invFun := fun t => tripleToContourPathsAt hij hj t.1 t.2.1 t.2.2
  left_inv := by
    rintro ⟨⟨xs, hlen, hhead, hlast, hchain⟩, hi, hj'⟩
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [contourPathsAtToTriple, tripleToContourPathsAt]
    have hrec := take_drop_reconstruct xs i j hij (by omega : j < xs.length)
    rw [← List.append_assoc]
    exact hrec
  right_inv := by
    rintro ⟨p, q, r⟩
    apply Prod.ext
    · apply Subtype.ext
      dsimp only [contourPathsAtToTriple, tripleToContourPathsAt]
      exact take_reconstruct_of_triple p.2.1
    · apply Prod.ext
      · apply Subtype.ext
        dsimp only [contourPathsAtToTriple, tripleToContourPathsAt]
        exact extract_q_of_triple p.2.1 q.2.1 p.2.2.2.1 q.2.2.1
      · apply Subtype.ext
        dsimp only [contourPathsAtToTriple, tripleToContourPathsAt]
        exact drop_reconstruct_of_triple p.2.1 q.2.1 p.2.2.2.1 q.2.2.1 q.2.2.2.1 r.2.2.1 hij

/-- The number of plane trees with `n` edges whose contour has heights `a` and `b` at the times
`i ≤ j`. -/
theorem card_contourAt_eq (n i j a b : ℕ) (hij : i ≤ j) (hj : j ≤ 2 * n) :
    Nat.card {t : PlaneTreeWithEdges n // t.1.contourAt i = a ∧ t.1.contourAt j = b} =
      pathCount i 0 a * pathCount (j - i) a b * pathCount (2 * n - j) b 0 := by
  have h1 : Nat.card {t : PlaneTreeWithEdges n // t.1.contourAt i = a ∧ t.1.contourAt j = b} =
      Nat.card (ContourPathsAt n i j a b) := by
    refine Nat.card_congr (Equiv.subtypeEquiv (contourEquiv n) ?_)
    intro t
    have hi_le : i ≤ 2 * n := le_trans hij hj
    have hcont_i : t.1.contourAt i = a ↔ t.1.contour[i]? = some a := by
      have hlen : t.1.contour.length = 2 * n + 1 := by
        rw [PlaneTree.length_contour, t.2]; simp
      have hlt : i < t.1.contour.length := by omega
      rw [PlaneTree.contourAt, List.getD_eq_getElem _ _ hlt, List.getElem?_eq_getElem hlt]
      exact ⟨fun h => congrArg some h, fun h => Option.some.inj h⟩
    have hcont_j : t.1.contourAt j = b ↔ t.1.contour[j]? = some b := by
      have hlen : t.1.contour.length = 2 * n + 1 := by
        rw [PlaneTree.length_contour, t.2]; simp
      have hlt : j < t.1.contour.length := by omega
      rw [PlaneTree.contourAt, List.getD_eq_getElem _ _ hlt, List.getElem?_eq_getElem hlt]
      exact ⟨fun h => congrArg some h, fun h => Option.some.inj h⟩
    rw [contourEquiv_val]
    exact and_congr hcont_i hcont_j
  rw [h1, Nat.card_congr (contourPathsAtEquivTriple hij hj)]
  rw [Nat.card_prod, Nat.card_prod, card_pathList, card_pathList, card_pathList]
  rw [← mul_assoc]

private lemma contourAt_le (t : PlaneTree) (m : ℕ) : t.contourAt m ≤ m := by
  by_cases hm : m < t.contour.length
  · induction m with
    | zero => simp [PlaneTree.contourAt_zero]
    | succ k ih =>
      have hk : k < t.contour.length := by omega
      have hstep := (List.isChain_iff_getElem.mp (PlaneTree.isChain_contour t)) k hm
      have hk_eq : t.contourAt k = t.contour[k] := by
        rw [PlaneTree.contourAt, List.getD_eq_getElem _ _ hk]
      have hk1_eq : t.contourAt (k + 1) = t.contour[k + 1] := by
        rw [PlaneTree.contourAt, List.getD_eq_getElem _ _ hm]
      have ih' : t.contourAt k ≤ k := ih hk
      rw [hk_eq] at ih'
      rw [hk1_eq]
      rcases hstep with h | h <;> omega
  · have hzero : t.contourAt m = 0 := by
      rw [PlaneTree.contourAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hm)]
      simp
    omega

private lemma card_planeTreeWithEdges (n : ℕ) :
    Nat.card (PlaneTreeWithEdges n) = pathCount (2 * n) 0 0 := by
  have h := card_contourAt_eq n 0 0 0 0 (le_refl 0) (by omega)
  have hsub : Nat.card {t : PlaneTreeWithEdges n // t.1.contourAt 0 = 0 ∧ t.1.contourAt 0 = 0}
      = Nat.card (PlaneTreeWithEdges n) := by
    refine Nat.card_congr ?_
    exact { toFun := Subtype.val
            invFun := fun t => ⟨t, by simp [PlaneTree.contourAt_zero]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [hsub] at h
  simpa [pathCount] using h

private lemma scaledContour_eq_lin {n : ℕ} (t : PlaneTreeWithEdges n) (s : I) :
    scaledContour n t s = (√(2 * (n : ℝ)))⁻¹ * t.1.contourLin ((2 * (n : ℝ)) * (s : ℝ)) := by
  rw [scaledContour, ContinuousMap.smul_apply, smul_eq_mul, PlaneTree.contourFunction_eq_contourLin]
  have h1 : t.1.size - 1 = n := by rw [t.2]; simp
  have h : ((2 * (t.1.size - 1) : ℕ) : ℝ) = 2 * (n : ℝ) := by
    rw [h1]
    push_cast
    ring
  rw [h]

private noncomputable def gridPt (n i : ℕ) (hn : 1 ≤ n) (hi : i ≤ 2 * n) : I :=
  ⟨(i : ℝ) / (2 * (n : ℝ)), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      exact_mod_cast hi⟩

private lemma scaledContour_grid (n i : ℕ) (t : PlaneTreeWithEdges n) (hn : 1 ≤ n) (hi : i ≤ 2 * n)
    :
    scaledContour n t (gridPt n i hn hi) = (√(2 * (n : ℝ)))⁻¹ * (t.1.contourAt i : ℝ) := by
  rw [scaledContour_eq_lin]
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hs : (2 * (n : ℝ)) * ((gridPt n i hn hi : I) : ℝ) = (i : ℝ) := by
    simp only [gridPt]
    field_simp
  rw [hs, PlaneTree.contourLin_natCast]

private lemma abs_scaledContour_sub_le {n : ℕ} (hn : 1 ≤ n) (t : PlaneTreeWithEdges n) (s u : I) :
    |scaledContour n t s - scaledContour n t u| ≤ √(2 * (n : ℝ)) * |(s : ℝ) - (u : ℝ)| := by
  rw [scaledContour_eq_lin, scaledContour_eq_lin]
  have hlin := PlaneTree.abs_contourLin_sub_le t.1
    (x := (2 * (n : ℝ)) * (s : ℝ)) (y := (2 * (n : ℝ)) * (u : ℝ))
    (mul_nonneg (by positivity) s.2.1) (mul_nonneg (by positivity) u.2.1)
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have harg : |(2 * (n : ℝ)) * (s : ℝ) - (2 * (n : ℝ)) * (u : ℝ)|
      = (2 * (n : ℝ)) * |(s : ℝ) - (u : ℝ)| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  rw [harg] at hlin
  calc
    (√(2 * (n : ℝ)))⁻¹ * |t.1.contourLin (2 * (n : ℝ) * ↑s) -
        t.1.contourLin (2 * (n : ℝ) * ↑u)|
        ≤ (√(2 * (n : ℝ)))⁻¹ * ((2 * (n : ℝ)) * |(s : ℝ) - (u : ℝ)|) :=
          mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = √(2 * (n : ℝ)) * |(s : ℝ) - (u : ℝ)| := by
          have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
          have hsqrt_ne : √(2 * (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
          have hx_sq : √(2 * (n : ℝ)) * √(2 * (n : ℝ)) = 2 * (n : ℝ) := by
            rw [← sq]; exact Real.sq_sqrt hpos.le
          have hcoef : (√(2 * (n : ℝ)))⁻¹ * (2 * (n : ℝ)) = √(2 * (n : ℝ)) := by
            calc
              (√(2 * (n : ℝ)))⁻¹ * (2 * (n : ℝ))
                  = (√(2 * (n : ℝ)))⁻¹ * (√(2 * (n : ℝ)) * √(2 * (n : ℝ))) := by rw [hx_sq]
              _ = ((√(2 * (n : ℝ)))⁻¹ * √(2 * (n : ℝ))) * √(2 * (n : ℝ)) := by rw [mul_assoc]
              _ = √(2 * (n : ℝ)) := by rw [inv_mul_cancel₀ hsqrt_ne, one_mul]
          rw [← mul_assoc, hcoef]

private lemma sqrt_pow_two_mul {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (√x) ^ (2 * m) = x ^ m := by
  rw [pow_mul, Real.sq_sqrt hx]

private lemma edist_rpow_eq_ofReal (x y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    edist x y ^ r = ENNReal.ofReal (|x - y| ^ r) := by
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr, Real.dist_eq]

private lemma lintegral_uniformLaw_ofReal {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂(uniformLaw α : Measure α) =
      ENNReal.ofReal ((∑ a, g a) / (Fintype.card α : ℝ)) := by
  rw [lintegral_uniformLaw]
  have hsum : ∑ a, ENNReal.ofReal (g a) = ENNReal.ofReal (∑ a, g a) :=
    (ENNReal.ofReal_sum_of_nonneg (fun a _ => hg a)).symm
  rw [hsum]
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard_ne : (Fintype.card α : ℝ≥0∞) = ENNReal.ofReal (Fintype.card α : ℝ) := by
    rw [ENNReal.ofReal_natCast]
  rw [hcard_ne, ← ENNReal.ofReal_div_of_pos hcard_pos]

private lemma exists_sum_contourAt_increment_le (m : ℕ) :
    ∃ K : ℝ≥0, ∀ (n i j : ℕ) (_hij : i ≤ j) (_hj : j ≤ 2 * n),
      ∑ t : PlaneTreeWithEdges n, |(t.1.contourAt i : ℝ) - (t.1.contourAt j : ℝ)| ^ (2 * m) ≤
        (K : ℝ) * ((j : ℝ) - i) ^ m * (Nat.card (PlaneTreeWithEdges n) : ℝ) := by
  obtain ⟨K₀, hK₀⟩ := exists_moment_excursion_increment_le m
  refine ⟨⟨max K₀ 0, le_max_right _ _⟩, ?_⟩
  intro n i j _hij _hj
  have hcard : Nat.card (PlaneTreeWithEdges n) = pathCount (2 * n) 0 0 := card_planeTreeWithEdges n
  have hpow (x : ℝ) : |x| ^ (2 * m) = x ^ (2 * m) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  have hsum : ∑ t : PlaneTreeWithEdges n, |(t.1.contourAt i : ℝ) - (t.1.contourAt j : ℝ)| ^ (2 * m)
      = ∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a * pathCount (j - i) a b * pathCount (2 * n - j) b 0 : ℕ) : ℝ) *
            ((a : ℝ) - b) ^ (2 * m) := by
    let f : PlaneTreeWithEdges n → ℕ × ℕ := fun t => (t.1.contourAt i, t.1.contourAt j)
    let g : ℕ × ℕ → ℝ := fun p => ((p.1 : ℝ) - p.2) ^ (2 * m)
    let S : Finset (ℕ × ℕ) := range (2 * n + 1) ×ˢ range (2 * n + 1)
    have hmemS : ∀ t : PlaneTreeWithEdges n, f t ∈ S := by
      intro t
      simp only [S, Finset.mem_product, Finset.mem_range, f]
      have h1 := contourAt_le t.1 i
      have h2 := contourAt_le t.1 j
      constructor <;> omega
    have hfib := Finset.sum_fiberwise_of_maps_to'
      (s := (Finset.univ : Finset (PlaneTreeWithEdges n))) (t := S) (g := f)
      (fun t _ => hmemS t) g
    have hlhs : ∑ t : PlaneTreeWithEdges n,
        |(t.1.contourAt i : ℝ) - (t.1.contourAt j : ℝ)| ^ (2 * m)
        = ∑ t ∈ (Finset.univ : Finset (PlaneTreeWithEdges n)), g (f t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [g, f, hpow]
    rw [hlhs, ← hfib]
    change ∑ p ∈ range (2 * n + 1) ×ˢ range (2 * n + 1),
      ∑ t ∈ (Finset.univ : Finset (PlaneTreeWithEdges n)) with f t = p, g p = _
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    refine Finset.sum_congr rfl fun b hb => ?_
    have hfiber_card : (Finset.univ.filter (fun t : PlaneTreeWithEdges n => f t = (a, b))).card =
        Nat.card {t : PlaneTreeWithEdges n // t.1.contourAt i = a ∧ t.1.contourAt j = b} := by
      let hfin : Fintype (PlaneTreeWithEdges n) := Fintype.ofFinite (PlaneTreeWithEdges n)
      have h1 : (Finset.univ.filter (fun t : PlaneTreeWithEdges n => f t = (a, b))).card =
          Fintype.card {t : PlaneTreeWithEdges n // f t = (a, b)} :=
        (Fintype.card_subtype (fun t : PlaneTreeWithEdges n => f t = (a, b))).symm
      have h2 : Fintype.card {t : PlaneTreeWithEdges n // f t = (a, b)} =
          Fintype.card {t : PlaneTreeWithEdges n // t.1.contourAt i = a ∧ t.1.contourAt j = b} := by
        apply Fintype.card_congr
        exact Equiv.subtypeEquiv (Equiv.refl _) (by intro t; simp [f])
      rw [h1, h2, ← Nat.card_eq_fintype_card]
    calc
      ∑ t ∈ Finset.univ.filter (fun t : PlaneTreeWithEdges n => f t = (a, b)), g (a, b)
          = ((Finset.univ.filter (fun t : PlaneTreeWithEdges n => f t = (a, b))).card : ℝ) *
              g (a, b) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.card {t : PlaneTreeWithEdges n // t.1.contourAt i = a ∧ t.1.contourAt j = b} : ℝ) *
            g (a, b) := by rw [hfiber_card]
      _ = ((pathCount i 0 a * pathCount (j - i) a b * pathCount (2 * n - j) b 0 : ℕ) : ℝ) *
            ((a : ℝ) - b) ^ (2 * m) := by
            rw [card_contourAt_eq n i j a b _hij _hj]
  rw [hsum, hcard]
  have hji_nonneg : (0 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast _hij
    linarith
  have hpow_nonneg : (0 : ℝ) ≤ ((j : ℝ) - i) ^ m := pow_nonneg hji_nonneg m
  have hsum_cast : (∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1),
      ((pathCount i 0 a * pathCount (j - i) a b * pathCount (2 * n - j) b 0 : ℕ) : ℝ) *
        ((a : ℝ) - b) ^ (2 * m))
      = ∑ a ∈ range (2 * n + 1), ∑ b ∈ range (2 * n + 1),
          ((pathCount i 0 a : ℝ) * (pathCount (j - i) a b : ℝ) *
            (pathCount (2 * n - j) b 0 : ℝ)) * ((a : ℝ) - b) ^ (2 * m) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast
    ring
  rw [hsum_cast]
  have hKle : K₀ * ((j : ℝ) - i) ^ m * (pathCount (2 * n) 0 0 : ℝ) ≤
      max K₀ 0 * ((j : ℝ) - i) ^ m * (pathCount (2 * n) 0 0 : ℝ) := by
    have h1 : K₀ * ((j : ℝ) - i) ^ m ≤ max K₀ 0 * ((j : ℝ) - i) ^ m :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nonneg
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  exact le_trans (hK₀ n i j _hij _hj) hKle

private lemma exists_grid_scaledContour_sum_le (m : ℕ) :
    ∃ K : ℝ≥0, ∀ (n i j : ℕ) (hn : 1 ≤ n) (hij : i ≤ j) (hj : j ≤ 2 * n),
      ∑ t : PlaneTreeWithEdges n,
        |(scaledContour n t (gridPt n i hn (le_trans hij hj)) : ℝ) -
          (scaledContour n t (gridPt n j hn hj) : ℝ)| ^ (2 * m) ≤
        (K : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) *
          |((gridPt n i hn (le_trans hij hj) : I) : ℝ) - (gridPt n j hn hj : ℝ)| ^ m := by
  obtain ⟨K₁, hK₁⟩ := exists_sum_contourAt_increment_le m
  refine ⟨K₁, ?_⟩
  intro n i j hn hij hj
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have h2n_ne : (2 * (n : ℝ)) ≠ 0 := ne_of_gt h2n_pos
  have hx : (0 : ℝ) ≤ 2 * (n : ℝ) := h2n_pos.le
  have hterm (t : PlaneTreeWithEdges n) :
      |(scaledContour n t (gridPt n i hn (le_trans hij hj)) : ℝ) -
          (scaledContour n t (gridPt n j hn hj) : ℝ)| ^ (2 * m)
        = ((2 * (n : ℝ))⁻¹) ^ m * |(t.1.contourAt i : ℝ) - (t.1.contourAt j : ℝ)| ^ (2 * m) := by
    rw [scaledContour_grid n i t hn (le_trans hij hj), scaledContour_grid n j t hn hj]
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hcoef : ((√(2 * (n : ℝ)))⁻¹) ^ (2 * m) = ((2 * (n : ℝ))⁻¹) ^ m := by
      rw [pow_mul, inv_pow, Real.sq_sqrt hx]
    rw [mul_pow, hcoef]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hbound := hK₁ n i j hij hj
  have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hgrid_eq : |((gridPt n i hn (le_trans hij hj) : I) : ℝ) - (gridPt n j hn hj : ℝ)|
      = ((j : ℝ) - i) / (2 * (n : ℝ)) := by
    simp only [gridPt]
    have heq : (i : ℝ) / (2 * (n : ℝ)) - (j : ℝ) / (2 * (n : ℝ)) =
        -(((j : ℝ) - i) / (2 * (n : ℝ))) := by ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (by linarith) h2n_pos.le)]
  calc
    ((2 * (n : ℝ))⁻¹) ^ m *
        ∑ t : PlaneTreeWithEdges n, |(t.1.contourAt i : ℝ) - (t.1.contourAt j : ℝ)| ^ (2 * m)
        ≤ ((2 * (n : ℝ))⁻¹) ^ m * ((K₁ : ℝ) * ((j : ℝ) - i) ^ m *
            (Nat.card (PlaneTreeWithEdges n) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (K₁ : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) * (((j : ℝ) - i) / (2 * (n : ℝ))) ^ m := by
          rw [div_pow, div_eq_mul_inv, ← inv_pow]
          ring
    _ = (K₁ : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) *
          |((gridPt n i hn (le_trans hij hj) : I) : ℝ) - (gridPt n j hn hj : ℝ)| ^ m := by
          rw [hgrid_eq]

private lemma grid_scaledContour_sum_le (m : ℕ) :
    ∃ K : ℝ≥0, ∀ (n : ℕ) (hn : 1 ≤ n) (i j : ℕ) (hi : i ≤ 2 * n) (hj : j ≤ 2 * n),
      ∑ t : PlaneTreeWithEdges n,
        |(scaledContour n t (gridPt n i hn hi) : ℝ) -
          (scaledContour n t (gridPt n j hn hj) : ℝ)| ^ (2 * m) ≤
        (K : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) *
          |((gridPt n i hn hi : I) : ℝ) - (gridPt n j hn hj : ℝ)| ^ m := by
  obtain ⟨K, hK⟩ := exists_grid_scaledContour_sum_le m
  refine ⟨K, ?_⟩
  intro n hn i j hi hj
  by_cases hij : i ≤ j
  · exact hK n i j hn hij hj
  · have hji : j ≤ i := le_of_not_ge hij
    have h := hK n j i hn hji hi
    have habs : |((gridPt n i hn hi : I) : ℝ) - (gridPt n j hn hj : ℝ)|
        = |((gridPt n j hn hj : I) : ℝ) - (gridPt n i hn hi : ℝ)| := abs_sub_comm _ _
    rw [habs]
    refine le_trans ?_ h
    refine Finset.sum_le_sum fun t _ => ?_
    rw [abs_sub_comm]

private noncomputable def nearestGrid (n : ℕ) (s : I) : ℕ :=
  ⌊(2 * (n : ℝ)) * (s : ℝ)⌋₊

private lemma nearestGrid_le (n : ℕ) (s : I) : nearestGrid n s ≤ 2 * n := by
  rw [nearestGrid]
  have h2n : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
  have h : 2 * (n : ℝ) * (s : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    calc
      2 * (n : ℝ) * (s : ℝ) ≤ 2 * (n : ℝ) * 1 := mul_le_mul_of_nonneg_left s.2.2 h2n
      _ = 2 * (n : ℝ) := mul_one _
      _ = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  have hfl : ⌊2 * (n : ℝ) * (s : ℝ)⌋₊ ≤ ⌊((2 * n : ℕ) : ℝ)⌋₊ := Nat.floor_mono h
  rw [Nat.floor_natCast] at hfl
  exact hfl

private lemma abs_sub_nearestGrid_le {n : ℕ} (hn : 1 ≤ n) (s : I) :
    |(s : ℝ) - ((nearestGrid n s : ℝ) / (2 * (n : ℝ)))| ≤ 1 / (2 * (n : ℝ)) := by
  set k := nearestGrid n s
  have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hx0 : 0 ≤ 2 * (n : ℝ) * (s : ℝ) := mul_nonneg hpos.le s.2.1
  have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) * (s : ℝ) := Nat.floor_le hx0
  have hk_lt : 2 * (n : ℝ) * (s : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have heq : (s : ℝ) - (k : ℝ) / (2 * (n : ℝ)) =
      (2 * (n : ℝ) * (s : ℝ) - k) / (2 * (n : ℝ)) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos]
  rw [abs_of_nonneg (sub_nonneg.mpr hk_le)]
  linarith

private lemma add_three_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (m : ℕ) :
    (a + b + c) ^ (2 * m) ≤ (3 : ℝ) ^ (2 * m) * (a ^ (2 * m) + b ^ (2 * m) + c ^ (2 * m)) := by
  have hmax_nonneg : 0 ≤ max a (max b c) := le_trans ha (le_max_left _ _)
  have hle : a + b + c ≤ 3 * max a (max b c) := by
    have ha' : a ≤ max a (max b c) := le_max_left _ _
    have hb' : b ≤ max a (max b c) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hc' : c ≤ max a (max b c) := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have h1 : (a + b + c) ^ (2 * m) ≤ (3 * max a (max b c)) ^ (2 * m) :=
    pow_le_pow_left₀ (by linarith) hle _
  have h2 : (max a (max b c)) ^ (2 * m) ≤ a ^ (2 * m) + b ^ (2 * m) + c ^ (2 * m) := by
    rcases le_total a (max b c) with h | h
    · rw [max_eq_right h]
      rcases le_total b c with hbc | hbc
      · rw [max_eq_right hbc]
        have h1 : 0 ≤ a ^ (2 * m) := by positivity
        have h2 : 0 ≤ b ^ (2 * m) := by positivity
        linarith
      · rw [max_eq_left hbc]
        have h1 : 0 ≤ a ^ (2 * m) := by positivity
        have h2 : 0 ≤ c ^ (2 * m) := by positivity
        linarith
    · rw [max_eq_left h]
      have h1 : 0 ≤ b ^ (2 * m) := by positivity
      have h2 : 0 ≤ c ^ (2 * m) := by positivity
      linarith
  calc
    (a + b + c) ^ (2 * m) ≤ (3 * max a (max b c)) ^ (2 * m) := h1
    _ = (3 : ℝ) ^ (2 * m) * (max a (max b c)) ^ (2 * m) := mul_pow _ _ _
    _ ≤ (3 : ℝ) ^ (2 * m) * (a ^ (2 * m) + b ^ (2 * m) + c ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma scaledContour_zero (t : PlaneTreeWithEdges 0) (s : I) :
    scaledContour 0 t s = 0 := by
  simp [scaledContour]

private lemma exists_sum_scaledContour_increment_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ K : ℝ≥0, ∀ (n : ℕ) (s u : I),
      ∑ t : PlaneTreeWithEdges n,
          |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m) ≤
        (K : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) * |(s : ℝ) - (u : ℝ)| ^ m := by
  obtain ⟨K₁, hK₁⟩ := grid_scaledContour_sum_le m
  let K : ℝ≥0 := ⟨max 1 ((3 : ℝ) ^ (2 * m) * (2 + (K₁ : ℝ) * (3 : ℝ) ^ m)),
    le_trans zero_le_one (le_max_left _ _)⟩
  refine ⟨K, ?_⟩
  intro n s u
  by_cases hn0 : n = 0
  · subst hn0
    have hzero : ∀ t : PlaneTreeWithEdges 0,
        |(scaledContour 0 t s : ℝ) - (scaledContour 0 t u : ℝ)| ^ (2 * m) = 0 := by
      intro t
      rw [scaledContour_zero t s, scaledContour_zero t u]
      simp [zero_pow (by omega : 2 * m ≠ 0)]
    rw [Finset.sum_eq_zero (fun t _ => hzero t)]
    positivity
  · have hn : 1 ≤ n := by omega
    let hfin : Fintype (PlaneTreeWithEdges n) := Fintype.ofFinite (PlaneTreeWithEdges n)
    have hcard_eq : (Fintype.card (PlaneTreeWithEdges n) : ℝ) =
        (Nat.card (PlaneTreeWithEdges n) : ℝ) := by
      rw [Nat.card_eq_fintype_card]
    let d : ℝ := |(s : ℝ) - (u : ℝ)|
    have hd_nonneg : 0 ≤ d := abs_nonneg _
    by_cases hd_small : d ≤ 1 / (2 * (n : ℝ))
    · have hpt : ∀ t : PlaneTreeWithEdges n,
          |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m) ≤ d ^ m := by
        intro t
        have h1 := abs_scaledContour_sub_le hn t s u
        have h2 : |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)
            ≤ (√(2 * (n : ℝ)) * d) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) h1 _
        have h3 : (√(2 * (n : ℝ)) * d) ^ (2 * m) = (2 * (n : ℝ)) ^ m * d ^ (2 * m) := by
          rw [mul_pow, sqrt_pow_two_mul (by positivity) m]
        have h4 : d ^ (2 * m) ≤ d ^ m * (1 / (2 * (n : ℝ))) ^ m := by
          have hdm : d ^ (2 * m) = d ^ m * d ^ m := by rw [← pow_add]; congr 1; omega
          rw [hdm]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_nonneg hd_small m) (pow_nonneg
              hd_nonneg m)
        have h5 : (2 * (n : ℝ)) ^ m * (d ^ m * (1 / (2 * (n : ℝ))) ^ m) = d ^ m := by
          have h2npos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
          have hprod : (2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) = 1 := by field_simp
          calc
            (2 * (n : ℝ)) ^ m * (d ^ m * (1 / (2 * (n : ℝ))) ^ m)
                = d ^ m * ((2 * (n : ℝ)) ^ m * (1 / (2 * (n : ℝ))) ^ m) := by ring
            _ = d ^ m * ((2 * (n : ℝ)) * (1 / (2 * (n : ℝ)))) ^ m := by rw [← mul_pow]
            _ = d ^ m * 1 ^ m := by rw [hprod]
            _ = d ^ m := by simp
        calc
          |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)
              ≤ (2 * (n : ℝ)) ^ m * d ^ (2 * m) := h3 ▸ h2
          _ ≤ (2 * (n : ℝ)) ^ m * (d ^ m * (1 / (2 * (n : ℝ))) ^ m) :=
                mul_le_mul_of_nonneg_left h4 (pow_nonneg (by positivity) m)
          _ = d ^ m := h5
      calc
        ∑ t : PlaneTreeWithEdges n,
            |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)
            ≤ ∑ _t : PlaneTreeWithEdges n, d ^ m := Finset.sum_le_sum fun t _ => hpt t
        _ = (Fintype.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        _ = (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by rw [hcard_eq]
        _ ≤ (K : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by
              have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
                show (1 : ℝ) ≤ max 1 ((3 : ℝ) ^ (2 * m) * (2 + (K₁ : ℝ) * (3 : ℝ) ^ m))
                exact le_max_left _ _
              have hcard_nonneg : 0 ≤ (Nat.card (PlaneTreeWithEdges n) : ℝ) := by positivity
              have hdm_nonneg : 0 ≤ d ^ m := pow_nonneg hd_nonneg m
              calc
                (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m
                    = 1 * ((Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m) := by ring
                _ ≤ (K : ℝ) * ((Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m) :=
                      mul_le_mul_of_nonneg_right hK1 (mul_nonneg hcard_nonneg hdm_nonneg)
                _ = (K : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by ring
    · have hd_large : 1 / (2 * (n : ℝ)) < d := not_le.mp hd_small
      have hd_pos : 0 < d := by
        have h2npos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
        have : 0 < 1 / (2 * (n : ℝ)) := by positivity
        linarith
      let i := nearestGrid n s
      let j := nearestGrid n u
      have hi_le : i ≤ 2 * n := nearestGrid_le n s
      have hj_le : j ≤ 2 * n := nearestGrid_le n u
      let s₀ : I := gridPt n i hn hi_le
      let u₀ : I := gridPt n j hn hj_le
      have hss₀ : |(s : ℝ) - (s₀ : ℝ)| ≤ 1 / (2 * (n : ℝ)) := by
        simpa only [s₀, i, gridPt] using abs_sub_nearestGrid_le hn s
      have huu₀ : |(u : ℝ) - (u₀ : ℝ)| ≤ 1 / (2 * (n : ℝ)) := by
        simpa only [u₀, j, gridPt] using abs_sub_nearestGrid_le hn u
      have hsu₀ : |(s₀ : ℝ) - (u₀ : ℝ)| ≤ 3 * d := by
        have htri : |(s₀ : ℝ) - (u₀ : ℝ)|
            ≤ |(s₀ : ℝ) - (s : ℝ)| + |(s : ℝ) - (u : ℝ)| + |(u : ℝ) - (u₀ : ℝ)| := by
          have h1 := abs_add_le ((s₀ : ℝ) - (s : ℝ)) ((s : ℝ) - (u : ℝ))
          have h2 := abs_add_le (((s₀ : ℝ) - (s : ℝ)) + ((s : ℝ) - (u : ℝ))) ((u : ℝ) - (u₀ : ℝ))
          calc
            |(s₀ : ℝ) - (u₀ : ℝ)| =
                |((s₀ : ℝ) - (s : ℝ)) + ((s : ℝ) - (u : ℝ)) + ((u : ℝ) - (u₀ : ℝ))| := by ring_nf
            _ ≤ |((s₀ : ℝ) - (s : ℝ)) + ((s : ℝ) - (u : ℝ))| + |(u : ℝ) - (u₀ : ℝ)| := h2
            _ ≤ _ := by linarith [h1, h2]
        have h1 : |(s₀ : ℝ) - (s : ℝ)| ≤ 1 / (2 * (n : ℝ)) := by
          rw [abs_sub_comm]; exact hss₀
        have h2 : |(u : ℝ) - (u₀ : ℝ)| ≤ 1 / (2 * (n : ℝ)) := huu₀
        linarith
      have ha_pow : ∀ t : PlaneTreeWithEdges n,
          |(scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)| ^ (2 * m) ≤ d ^ m := by
        intro t
        have h1 := abs_scaledContour_sub_le hn t s s₀
        have h2 : |(scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)|
            ≤ √(2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) := by
          refine le_trans h1 ?_
          exact mul_le_mul_of_nonneg_left hss₀ (Real.sqrt_nonneg _)
        have h3 : |(scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)| ^ (2 * m)
            ≤ (√(2 * (n : ℝ)) * (1 / (2 * (n : ℝ)))) ^ (2 * m) :=
                pow_le_pow_left₀ (abs_nonneg _) h2 _
        have h4 : (√(2 * (n : ℝ)) * (1 / (2 * (n : ℝ)))) ^ (2 * m)
            = (2 * (n : ℝ)) ^ m * (1 / (2 * (n : ℝ))) ^ (2 * m) := by
          rw [mul_pow, sqrt_pow_two_mul (by positivity) m]
        have h5 : (2 * (n : ℝ)) ^ m * (1 / (2 * (n : ℝ))) ^ (2 * m) = (1 / (2 * (n : ℝ))) ^ m := by
          have h2npos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
          have hpow : (1 / (2 * (n : ℝ))) ^ (2 * m)
              = ((1 / (2 * (n : ℝ))) ^ m) * ((1 / (2 * (n : ℝ))) ^ m) := by
            rw [← pow_add]; congr 1; omega
          have hprod : (2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) = 1 := by field_simp
          rw [hpow, ← mul_assoc, ← mul_pow, hprod, one_pow, one_mul]
        have h6 : (1 / (2 * (n : ℝ))) ^ m ≤ d ^ m :=
          pow_le_pow_left₀ (by positivity) hd_large.le m
        calc
          |(scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)| ^ (2 * m)
              ≤ (2 * (n : ℝ)) ^ m * (1 / (2 * (n : ℝ))) ^ (2 * m) := h4 ▸ h3
          _ = (1 / (2 * (n : ℝ))) ^ m := h5
          _ ≤ d ^ m := h6
      have hc_pow : ∀ t : PlaneTreeWithEdges n,
          |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m) ≤ d ^ m := by
        intro t
        have h1 := abs_scaledContour_sub_le hn t u₀ u
        have h2 : |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)|
            ≤ √(2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) := by
          refine le_trans h1 ?_
          have hcomm : |(u₀ : ℝ) - (u : ℝ)| = |(u : ℝ) - (u₀ : ℝ)| := abs_sub_comm _ _
          rw [hcomm]
          exact mul_le_mul_of_nonneg_left huu₀ (Real.sqrt_nonneg _)
        have h3 : |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)
            ≤ (√(2 * (n : ℝ)) * (1 / (2 * (n : ℝ)))) ^ (2 * m) :=
                pow_le_pow_left₀ (abs_nonneg _) h2 _
        have h4 : (√(2 * (n : ℝ)) * (1 / (2 * (n : ℝ)))) ^ (2 * m)
            = (2 * (n : ℝ)) ^ m * (1 / (2 * (n : ℝ))) ^ (2 * m) := by
          rw [mul_pow, sqrt_pow_two_mul (by positivity) m]
        have h5 : (2 * (n : ℝ)) ^ m * (1 / (2 * (n : ℝ))) ^ (2 * m) = (1 / (2 * (n : ℝ))) ^ m := by
          have h2npos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
          have hpow : (1 / (2 * (n : ℝ))) ^ (2 * m)
              = ((1 / (2 * (n : ℝ))) ^ m) * ((1 / (2 * (n : ℝ))) ^ m) := by
            rw [← pow_add]; congr 1; omega
          have hprod : (2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) = 1 := by field_simp
          rw [hpow, ← mul_assoc, ← mul_pow, hprod, one_pow, one_mul]
        have h6 : (1 / (2 * (n : ℝ))) ^ m ≤ d ^ m :=
          pow_le_pow_left₀ (by positivity) hd_large.le m
        calc
          |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)
              ≤ (2 * (n : ℝ)) ^ m * (1 / (2 * (n : ℝ))) ^ (2 * m) := h4 ▸ h3
          _ = (1 / (2 * (n : ℝ))) ^ m := h5
          _ ≤ d ^ m := h6
      have hb_sum : ∑ t : PlaneTreeWithEdges n,
          |(scaledContour n t s₀ : ℝ) - (scaledContour n t u₀ : ℝ)| ^ (2 * m)
          ≤ (K₁ : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) * (3 ^ m * d ^ m) := by
        have h := hK₁ n hn i j hi_le hj_le
        have hpow_b : |(s₀ : ℝ) - (u₀ : ℝ)| ^ m ≤ 3 ^ m * d ^ m := by
          have h1 : |(s₀ : ℝ) - (u₀ : ℝ)| ^ m ≤ (3 * d) ^ m :=
            pow_le_pow_left₀ (abs_nonneg _) hsu₀ m
          rw [mul_pow] at h1
          exact h1
        calc
          ∑ t : PlaneTreeWithEdges n,
              |(scaledContour n t s₀ : ℝ) - (scaledContour n t u₀ : ℝ)| ^ (2 * m)
              ≤ (K₁ : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) * |(s₀ : ℝ) - (u₀ : ℝ)| ^ m := by
                simpa only [s₀, u₀] using h
          _ ≤ (K₁ : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) * (3 ^ m * d ^ m) := by
                have hnonneg : 0 ≤ (K₁ : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) := by positivity
                exact mul_le_mul_of_nonneg_left hpow_b hnonneg
      have ha_sum : ∑ t : PlaneTreeWithEdges n,
          |(scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)| ^ (2 * m)
          ≤ (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by
        calc
          ∑ t : PlaneTreeWithEdges n,
              |(scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)| ^ (2 * m)
              ≤ ∑ _t : PlaneTreeWithEdges n, d ^ m := Finset.sum_le_sum fun t _ => ha_pow t
          _ = (Fintype.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          _ = (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by rw [hcard_eq]
      have hc_sum : ∑ t : PlaneTreeWithEdges n,
          |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)
          ≤ (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by
        calc
          ∑ t : PlaneTreeWithEdges n,
              |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)
              ≤ ∑ _t : PlaneTreeWithEdges n, d ^ m := Finset.sum_le_sum fun t _ => hc_pow t
          _ = (Fintype.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          _ = (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by rw [hcard_eq]
      have hpt_three : ∀ t : PlaneTreeWithEdges n,
          |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)
            ≤ (3 : ℝ) ^ (2 * m) *
              (|(scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)| ^ (2 * m) +
               |(scaledContour n t s₀ : ℝ) - (scaledContour n t u₀ : ℝ)| ^ (2 * m) +
               |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)) := by
        intro t
        have htri : |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)|
            ≤ |(scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)| +
              |(scaledContour n t s₀ : ℝ) - (scaledContour n t u₀ : ℝ)| +
              |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)| := by
          have h1 := abs_add_le ((scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ))
            ((scaledContour n t s₀ : ℝ) - (scaledContour n t u₀ : ℝ))
          have h2 := abs_add_le (((scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)) +
            ((scaledContour n t s₀ : ℝ) - (scaledContour n t u₀ : ℝ)))
            ((scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ))
          calc
            |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)|
                = |((scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)) +
                    ((scaledContour n t s₀ : ℝ) - (scaledContour n t u₀ : ℝ)) +
                    ((scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ))| := by ring_nf
            _ ≤ |((scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)) +
                    ((scaledContour n t s₀ : ℝ) - (scaledContour n t u₀ : ℝ))| +
                  |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)| := h2
            _ ≤ _ := by linarith [h1, h2]
        have h1 : |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)
            ≤ (|(scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)| +
                |(scaledContour n t s₀ : ℝ) - (scaledContour n t u₀ : ℝ)| +
                |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)|) ^ (2 * m) :=
          pow_le_pow_left₀ (abs_nonneg _) htri _
        exact le_trans h1 (add_three_pow_le (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) m)
      calc
        ∑ t : PlaneTreeWithEdges n,
            |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)
            ≤ ∑ t : PlaneTreeWithEdges n, (3 : ℝ) ^ (2 * m) *
                (|(scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)| ^ (2 * m) +
                 |(scaledContour n t s₀ : ℝ) - (scaledContour n t u₀ : ℝ)| ^ (2 * m) +
                 |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)) :=
              Finset.sum_le_sum fun t _ => hpt_three t
        _ = (3 : ℝ) ^ (2 * m) *
              (∑ t : PlaneTreeWithEdges n,
                  |(scaledContour n t s : ℝ) - (scaledContour n t s₀ : ℝ)| ^ (2 * m) +
               ∑ t : PlaneTreeWithEdges n,
                   |(scaledContour n t s₀ : ℝ) - (scaledContour n t u₀ : ℝ)| ^ (2 * m) +
               ∑ t : PlaneTreeWithEdges n,
                   |(scaledContour n t u₀ : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ (3 : ℝ) ^ (2 * m) *
              ((Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m +
               (K₁ : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) * (3 ^ m * d ^ m) +
               (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m) := by
              have hnonneg : 0 ≤ (3 : ℝ) ^ (2 * m) := by positivity
              refine mul_le_mul_of_nonneg_left ?_ hnonneg
              exact add_le_add (add_le_add ha_sum hb_sum) hc_sum
        _ = ((3 : ℝ) ^ (2 * m) * (2 + (K₁ : ℝ) * (3 : ℝ) ^ m)) *
              (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by ring
        _ ≤ (K : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by
              have hKle : ((3 : ℝ) ^ (2 * m) * (2 + (K₁ : ℝ) * (3 : ℝ) ^ m)) ≤ (K : ℝ) := by
                show ((3 : ℝ) ^ (2 * m) * (2 + (K₁ : ℝ) * (3 : ℝ) ^ m))
                    ≤ max 1 ((3 : ℝ) ^ (2 * m) * (2 + (K₁ : ℝ) * (3 : ℝ) ^ m))
                exact le_max_right _ _
              have hnonneg : 0 ≤ (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by positivity
              calc
                ((3 : ℝ) ^ (2 * m) * (2 + (K₁ : ℝ) * (3 : ℝ) ^ m)) *
                      (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m
                    = ((3 : ℝ) ^ (2 * m) * (2 + (K₁ : ℝ) * (3 : ℝ) ^ m)) *
                        ((Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m) := by ring
                _ ≤ (K : ℝ) * ((Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m) :=
                      mul_le_mul_of_nonneg_right hKle hnonneg
                _ = (K : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) * d ^ m := by ring

/-- The moments of the increments of the rescaled contour of a uniform plane tree are bounded
uniformly in its size. -/
theorem exists_lintegral_scaledContour_le (m : ℕ) :
    ∃ K : ℝ≥0, ∀ (n : ℕ) (s u : I),
      ∫⁻ t, edist (scaledContour n t s) (scaledContour n t u) ^ (2 * m : ℝ)
          ∂(uniformLaw (PlaneTreeWithEdges n) : Measure _) ≤
        K * edist s u ^ (m : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨1, ?_⟩
    intro n s u
    have hzero : (2 * (0 : ℝ)) = 0 := by norm_num
    have hzero' : ((2 * 0 : ℕ) : ℝ) = 0 := by norm_num
    simp only [hzero, hzero', ENNReal.rpow_zero]
    have h2 : ∫⁻ _t : PlaneTreeWithEdges n, (1 : ℝ≥0∞)
        ∂(uniformLaw (PlaneTreeWithEdges n) : Measure _) = 1 := by
      let hfin : Fintype (PlaneTreeWithEdges n) := Fintype.ofFinite (PlaneTreeWithEdges n)
      rw [lintegral_uniformLaw]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact ENNReal.div_self (by simp) (by simp)
    rw [h2]
    simp
  · have hm : 1 ≤ m := by omega
    obtain ⟨K, hK⟩ := exists_sum_scaledContour_increment_le m hm
    refine ⟨K, ?_⟩
    intro n s u
    let hfin : Fintype (PlaneTreeWithEdges n) := Fintype.ofFinite (PlaneTreeWithEdges n)
    have hcard_eq : (Fintype.card (PlaneTreeWithEdges n) : ℝ) =
        (Nat.card (PlaneTreeWithEdges n) : ℝ) := by
      rw [Nat.card_eq_fintype_card]
    have hrewrite : ∫⁻ t : PlaneTreeWithEdges n,
        edist (scaledContour n t s) (scaledContour n t u) ^ (2 * m : ℝ)
            ∂(uniformLaw (PlaneTreeWithEdges n) : Measure _)
        = ENNReal.ofReal ((∑ t : PlaneTreeWithEdges n,
            |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)) /
              (Fintype.card (PlaneTreeWithEdges n) : ℝ)) := by
      have hterm : ∀ t : PlaneTreeWithEdges n,
          edist (scaledContour n t s) (scaledContour n t u) ^ (2 * m : ℝ)
            = ENNReal.ofReal (|(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)) :=
                by
        intro t
        have h := edist_rpow_eq_ofReal (scaledContour n t s) (scaledContour n t u)
          (r := ((2 * m : ℕ) : ℝ)) (by positivity)
        rw [show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring]
        rw [h, Real.rpow_natCast]
      simp_rw [hterm]
      exact lintegral_uniformLaw_ofReal
        (fun t : PlaneTreeWithEdges n => |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^
            (2 * m))
        (fun t => by positivity)
    rw [hrewrite]
    have hsum_le := hK n s u
    have hsum_div : (∑ t : PlaneTreeWithEdges n,
        |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)) /
          (Fintype.card (PlaneTreeWithEdges n) : ℝ)
        ≤ (K : ℝ) * |(s : ℝ) - (u : ℝ)| ^ m := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (PlaneTreeWithEdges n) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      rw [div_le_iff₀ hcard_pos]
      calc
        ∑ t : PlaneTreeWithEdges n,
            |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)
            ≤ (K : ℝ) * (Nat.card (PlaneTreeWithEdges n) : ℝ) * |(s : ℝ) - (u : ℝ)| ^ m := hsum_le
        _ = (K : ℝ) * ((Fintype.card (PlaneTreeWithEdges n) : ℝ) * |(s : ℝ) - (u : ℝ)| ^ m) := by
              rw [hcard_eq]; ring
        _ = (K : ℝ) * |(s : ℝ) - (u : ℝ)| ^ m * (Fintype.card (PlaneTreeWithEdges n) : ℝ) := by ring
    have hnonneg_div : 0 ≤ (∑ t : PlaneTreeWithEdges n,
        |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)) /
          (Fintype.card (PlaneTreeWithEdges n) : ℝ) := by positivity
    calc
      ENNReal.ofReal ((∑ t : PlaneTreeWithEdges n,
          |(scaledContour n t s : ℝ) - (scaledContour n t u : ℝ)| ^ (2 * m)) /
            (Fintype.card (PlaneTreeWithEdges n) : ℝ))
          ≤ ENNReal.ofReal ((K : ℝ) * |(s : ℝ) - (u : ℝ)| ^ m) := ENNReal.ofReal_le_ofReal hsum_div
      _ = (K : ℝ≥0∞) * ENNReal.ofReal (|(s : ℝ) - (u : ℝ)| ^ m) := by
            rw [ENNReal.ofReal_mul (by positivity)]
            congr 1
            exact ENNReal.ofReal_coe_nnreal
      _ = (K : ℝ≥0∞) * edist s u ^ (m : ℝ) := by
            congr 1
            rw [Subtype.edist_mk_mk s.2 u.2]
            rw [← Real.rpow_natCast]
            exact (edist_rpow_eq_ofReal (s : ℝ) (u : ℝ) (r := (m : ℝ)) (by positivity)).symm

private lemma lintegral_one_uniformLaw {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    ∫⁻ _a, (1 : ℝ≥0∞) ∂(uniformLaw α : Measure α) = 1 := by
  let hfin : Fintype α := Fintype.ofFinite α
  rw [lintegral_uniformLaw]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.div_self (by simp) (by simp)

private lemma lintegral_map_uniformLaw_eq {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DiscreteMeasurableSpace α]
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (g : α → β) (F : β → ℝ≥0∞) :
    ∫⁻ b, F b ∂((uniformLaw α).map g) = ∫⁻ a, F (g a) ∂(uniformLaw α : Measure α) := by
  let hfin : Fintype α := Fintype.ofFinite α
  have hg : Measurable g := Measurable.of_discrete
  have hR : ∫⁻ a, F (g a) ∂(uniformLaw α : Measure α) =
      (∑ a, F (g a)) / (Fintype.card α : ℝ≥0∞) := lintegral_uniformLaw (fun a => F (g a))
  rw [hR]
  change ∫⁻ b, F b ∂(Measure.map g (Measure.uniformOfFinset (Finset.univ : Finset α))) = _
  rw [Measure.uniformOfFinset, Measure.map_finset_sum hg.aemeasurable]
  simp only [Finset.card_univ]
  rw [lintegral_finsetSum_measure (Finset.univ) F
    (fun a => Measure.map g ((Fintype.card α : ℝ≥0∞)⁻¹ • Measure.dirac a))]
  have hterm (a : α) :
      ∫⁻ b, F b ∂(Measure.map g ((Fintype.card α : ℝ≥0∞)⁻¹ • Measure.dirac a))
        = (Fintype.card α : ℝ≥0∞)⁻¹ * F (g a) := by
    rw [Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg]
    rw [lintegral_smul_measure, lintegral_dirac]
    rfl
  simp_rw [hterm]
  rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]

private lemma exists_holder_m {p β : ℝ} (_hp : 0 < p) (hβ : 0 < β) (hβ' : β < 1 / 2) :
    ∃ m : ℕ, 2 ≤ m ∧ p ≤ (2 * m : ℝ) ∧ β < (((m : ℝ) - 1) / (2 * m : ℝ)) := by
  let δ : ℝ := 1 / 2 - β
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * p) (max 2 (1 / δ)))
  have h2B : (2 : ℝ) ≤ max (2 * p) (max 2 (1 / δ)) :=
    le_trans (le_max_left 2 (1 / δ)) (le_max_right (2 * p) (max 2 (1 / δ)))
  have h2N : (2 : ℝ) < N := lt_of_le_of_lt h2B hN
  have hNpos : (0 : ℝ) < N := by linarith
  refine ⟨N, ?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
  · have h2pB : 2 * p ≤ max (2 * p) (max 2 (1 / δ)) := le_max_left _ _
    have h2pN : 2 * p < N := lt_of_le_of_lt h2pB hN
    linarith
  · have h1δB : 1 / δ ≤ max (2 * p) (max 2 (1 / δ)) :=
      le_trans (le_max_right 2 (1 / δ)) (le_max_right _ _)
    have h1δN : 1 / δ < N := lt_of_le_of_lt h1δB hN
    have hδN : 1 < δ * N := by
      have := (div_lt_iff₀ hδ).mp h1δN
      linarith
    have hhalf : 1 / (2 * (N : ℝ)) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have htarget : (((N : ℝ) - 1) / (2 * (N : ℝ))) = 1 / 2 - 1 / (2 * (N : ℝ)) := by
      field_simp
    rw [htarget]
    dsimp [δ] at hhalf
    linarith

private lemma ennreal_rpow_le_one_add {x : ℝ≥0∞} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    x ^ p ≤ 1 + x ^ q := by
  by_cases hx : x ≤ 1
  · have h1 : x ^ p ≤ 1 := by
      have := ENNReal.rpow_le_rpow hx hp.le
      simpa [ENNReal.one_rpow] using this
    exact le_trans h1 (le_add_right le_rfl)
  · have hx' : 1 < x := not_le.mp hx
    have h1 : x ^ p ≤ x ^ q := ENNReal.rpow_le_rpow_of_exponent_le hx'.le hpq
    exact le_trans h1 (le_add_left le_rfl)

/-- For each exponent less than `1 / 2`, the moments of the Hölder seminorms of the rescaled
contours are bounded uniformly in the size. -/
theorem exists_lintegral_holder_scaledContour_le {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hβ' : β < 1 / 2) :
    ∃ c : ℝ≥0, ∀ n : ℕ, ∫⁻ t, (⨆ (s : I) (u : I),
      edist (scaledContour n t s) (scaledContour n t u) ^ p / edist s u ^ (β * p))
      ∂(uniformLaw (PlaneTreeWithEdges n) : Measure _) ≤ c := by
  obtain ⟨m, hm2, hpm, hβm⟩ := exists_holder_m hp hβ hβ'
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hp0 : (0 : ℝ) < (2 * m : ℝ) := by positivity
  obtain ⟨c₀, hc₀⟩ := exists_lintegral_iSup_edist_div_le (p := (2 * m : ℝ)) (q := (m : ℝ))
    (β := β) hp0 hm1 hβ hβm
  obtain ⟨K, hK⟩ := exists_lintegral_scaledContour_le m
  refine ⟨1 + c₀ * K, ?_⟩
  intro n
  let P : Measure C(I, ℝ) := (uniformLaw (PlaneTreeWithEdges n)).map (scaledContour n)
  have hP_bound : ∀ s u : I,
      ∫⁻ f, edist (f s) (f u) ^ (2 * m : ℝ) ∂P ≤ (K : ℝ≥0∞) * edist s u ^ (m : ℝ) := by
    intro s u
    have hmap := lintegral_map_uniformLaw_eq (g := scaledContour n)
      (F := fun f : C(I, ℝ) => edist (f s) (f u) ^ (2 * m : ℝ))
    rw [hmap]
    exact hK n s u
  have hbound_2m : ∫⁻ f, (⨆ (s : I) (u : I),
      edist (f s) (f u) ^ (2 * m : ℝ) / edist s u ^ (β * (2 * m : ℝ))) ∂P ≤ (c₀ : ℝ≥0∞) * K :=
    hc₀ P K hP_bound
  have htransfer := lintegral_map_uniformLaw_eq (g := scaledContour n)
    (F := fun f : C(I, ℝ) => ⨆ (s : I) (u : I),
      edist (f s) (f u) ^ (2 * m : ℝ) / edist s u ^ (β * (2 * m : ℝ)))
  have hbound_2m' : ∫⁻ t, (⨆ (s : I) (u : I),
      edist (scaledContour n t s) (scaledContour n t u) ^ (2 * m : ℝ) /
        edist s u ^ (β * (2 * m : ℝ))) ∂(uniformLaw (PlaneTreeWithEdges n) : Measure _) ≤
      (c₀ : ℝ≥0∞) * K := by
    rw [← htransfer]
    exact hbound_2m
  have hpoint : ∀ f : C(I, ℝ),
      (⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)) ≤
        1 + (⨆ (s : I) (u : I), edist (f s) (f u) ^ (2 * m : ℝ) / edist s u ^ (β * (2 * m : ℝ))) :=
            by
    intro f
    refine iSup_le fun s => iSup_le fun u => ?_
    by_cases hY : edist s u = 0
    · have hsu : s = u := edist_eq_zero.mp hY
      subst hsu
      have hX : edist (f s) (f s) = 0 := edist_self _
      have hnum : edist (f s) (f s) ^ p = 0 := by rw [hX, ENNReal.zero_rpow_of_pos hp]
      have hY0 : edist s s = 0 := edist_self s
      have hden : edist s s ^ (β * p) = 0 := by
        rw [hY0, ENNReal.zero_rpow_of_pos (mul_pos hβ hp)]
      rw [hnum, hden]
      simp only [ENNReal.zero_div]
      exact zero_le
    · let X := edist (f s) (f u)
      let Y := edist s u
      have hXdiv : X ^ p / Y ^ (β * p) = (X / Y ^ β) ^ p := by
        rw [ENNReal.rpow_mul Y β p, ← ENNReal.div_rpow_of_nonneg X (Y ^ β) hp.le]
      have hXdiv2 : X ^ (2 * m : ℝ) / Y ^ (β * (2 * m : ℝ)) = (X / Y ^ β) ^ (2 * m : ℝ) := by
        rw [ENNReal.rpow_mul Y β (2 * m : ℝ), ← ENNReal.div_rpow_of_nonneg X (Y ^ β) hp0.le]
      calc
        X ^ p / Y ^ (β * p) = (X / Y ^ β) ^ p := hXdiv
        _ ≤ 1 + (X / Y ^ β) ^ (2 * m : ℝ) := ennreal_rpow_le_one_add hp hpm
        _ = 1 + X ^ (2 * m : ℝ) / Y ^ (β * (2 * m : ℝ)) := by rw [hXdiv2]
        _ ≤ 1 + (⨆ (s : I) (u : I),
              edist (f s) (f u) ^ (2 * m : ℝ) / edist s u ^ (β * (2 * m : ℝ))) :=
              add_le_add (le_refl (1 : ℝ≥0∞)) (le_iSup₂ (f := fun s u : I =>
                edist (f s) (f u) ^ (2 * m : ℝ) / edist s u ^ (β * (2 * m : ℝ))) s u)
  calc
    ∫⁻ t, (⨆ (s : I) (u : I), edist (scaledContour n t s) (scaledContour n t u) ^ p /
        edist s u ^ (β * p))
        ∂(uniformLaw (PlaneTreeWithEdges n) : Measure _)
        ≤ ∫⁻ t, (1 + (⨆ (s : I) (u : I),
            edist (scaledContour n t s) (scaledContour n t u) ^ (2 * m : ℝ) /
              edist s u ^ (β * (2 * m : ℝ)))) ∂(uniformLaw (PlaneTreeWithEdges n) : Measure _) :=
          lintegral_mono fun t => hpoint (scaledContour n t)
    _ = 1 + ∫⁻ t, (⨆ (s : I) (u : I),
            edist (scaledContour n t s) (scaledContour n t u) ^ (2 * m : ℝ) /
              edist s u ^ (β * (2 * m : ℝ))) ∂(uniformLaw (PlaneTreeWithEdges n) : Measure _) := by
          rw [lintegral_add_left measurable_const]
          rw [lintegral_one_uniformLaw]
    _ ≤ 1 + (c₀ : ℝ≥0∞) * K := by gcongr
    _ = ((1 + c₀ * K : ℝ≥0) : ℝ≥0∞) := by
          push_cast
          ring

end BrownianMap

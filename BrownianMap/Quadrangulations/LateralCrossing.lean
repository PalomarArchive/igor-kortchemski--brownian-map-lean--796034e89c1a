/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CutGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Simple geodesics from corners and lateral crossings of geodesics

This file proves rotation invariance of labelled contours and of the cyclic corner graph, shows
that a corner whose later labels are larger draws a simple geodesic given by the difference of
labels, and proves that a geodesic entering a subtree from the left or from the right meets a
simple geodesic drawn from a corner in the subtree.
-/

@[expose] public section

namespace BrownianMap

variable {V : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ} {G : SimpleGraph (Option V)}

private lemma c_mod (h : IsLabelledContour c N ℓ) {q : ℕ} (hq : q ≤ N) :
    c (q % N) = c q := by
  rcases lt_or_eq_of_le hq with hlt | rfl
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [Nat.mod_self]
    exact h.last.symm

private lemma c_mod_succ (h : IsLabelledContour c N ℓ) {a : ℕ} (ha : a < N) :
    c ((a + 1) % N) = c (a + 1) := by
  by_cases hlt : a + 1 < N
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : a + 1 = N := by omega
    rw [heq, Nat.mod_self]
    exact h.last.symm

private lemma exists_offset_mod_eq {N r k : ℕ} (hN : 0 < N) (hk : k < N) :
    ∃ p < N, (r + p) % N = k := by
  set r' := r % N with hr'def
  have hr' : r' < N := Nat.mod_lt r hN
  have hmod : ∀ p, (r + p) % N = (r' + p) % N := by
    intro p
    rw [hr'def, ← Nat.mod_add_mod r N p]
  by_cases hle : r' ≤ k
  · refine ⟨k - r', by omega, ?_⟩
    rw [hmod, show r' + (k - r') = k by omega, Nat.mod_eq_of_lt hk]
  · refine ⟨k + N - r', by omega, ?_⟩
    rw [hmod, show r' + (k + N - r') = k + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk]

private lemma cyclic_order_four {N a d1 d2 d3 : ℕ} (ha : a < N)
    (hd1 : 0 < d1) (hd12 : d1 < d2) (hd23 : d2 < d3) (hd3 : d3 < N) :
    (a < (a + d1) % N ∧ (a + d1) % N < (a + d2) % N ∧
      (a + d2) % N < (a + d3) % N) ∨
    ((a + d1) % N < (a + d2) % N ∧ (a + d2) % N < (a + d3) % N ∧
      (a + d3) % N < a) ∨
    ((a + d2) % N < (a + d3) % N ∧ (a + d3) % N < a ∧
      a < (a + d1) % N) ∨
    ((a + d3) % N < a ∧ a < (a + d1) % N ∧
      (a + d1) % N < (a + d2) % N) := by
  by_cases h3lt : a + d3 < N
  · left
    have h2lt : a + d2 < N := by omega
    have h1lt : a + d1 < N := by omega
    rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt, Nat.mod_eq_of_lt h3lt]
    omega
  · by_cases h2lt : a + d2 < N
    · right; right; right
      have h1lt : a + d1 < N := by omega
      have h3ge : N ≤ a + d3 := by omega
      have h3eq : (a + d3) % N = a + d3 - N := by
        rw [Nat.mod_eq_sub_mod h3ge, Nat.mod_eq_of_lt (by omega : a + d3 - N < N)]
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt, h3eq]
      omega
    · by_cases h1lt : a + d1 < N
      · right; right; left
        have h2ge : N ≤ a + d2 := by omega
        have h3ge : N ≤ a + d3 := by omega
        have h2eq : (a + d2) % N = a + d2 - N := by
          rw [Nat.mod_eq_sub_mod h2ge, Nat.mod_eq_of_lt (by omega : a + d2 - N < N)]
        have h3eq : (a + d3) % N = a + d3 - N := by
          rw [Nat.mod_eq_sub_mod h3ge, Nat.mod_eq_of_lt (by omega : a + d3 - N < N)]
        rw [Nat.mod_eq_of_lt h1lt, h2eq, h3eq]
        omega
      · right; left
        have h1ge : N ≤ a + d1 := by omega
        have h2ge : N ≤ a + d2 := by omega
        have h3ge : N ≤ a + d3 := by omega
        have h1eq : (a + d1) % N = a + d1 - N := by
          rw [Nat.mod_eq_sub_mod h1ge, Nat.mod_eq_of_lt (by omega : a + d1 - N < N)]
        have h2eq : (a + d2) % N = a + d2 - N := by
          rw [Nat.mod_eq_sub_mod h2ge, Nat.mod_eq_of_lt (by omega : a + d2 - N < N)]
        have h3eq : (a + d3) % N = a + d3 - N := by
          rw [Nat.mod_eq_sub_mod h3ge, Nat.mod_eq_of_lt (by omega : a + d3 - N < N)]
        rw [h1eq, h2eq, h3eq]
        omega

/-- A labelled contour read from its corner `r` is a labelled contour. -/
theorem IsLabelledContour.rotate (h : IsLabelledContour c N ℓ) (hN : 0 < N) (r : ℕ) :
    IsLabelledContour (fun p => c ((r + p) % N)) N ℓ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show c ((r + N) % N) = c ((r + 0) % N)
    simp
  · intro v
    obtain ⟨q, hq, rfl⟩ := h.exists_eq v
    have hq' : q % N < N := Nat.mod_lt q hN
    obtain ⟨p, hpN, hp⟩ := exists_offset_mod_eq (r := r) hN hq'
    refine ⟨p, le_of_lt hpN, ?_⟩
    show c ((r + p) % N) = c q
    rw [hp, c_mod h hq]
  · intro p hp
    set a := (r + p) % N with ha_def
    have ha : a < N := Nat.mod_lt _ hN
    have h1 : (r + (p + 1)) % N = (a + 1) % N := by
      rw [show r + (p + 1) = (r + p) + 1 by omega]
      exact (Nat.mod_add_mod (r + p) N 1).symm
    have h2 : c ((r + (p + 1)) % N) = c (a + 1) := by
      rw [h1, c_mod_succ h ha]
    have h3 : c ((r + p) % N) = c a := rfl
    rw [h2, h3]
    exact h.abs_sub_le a ha
  · intro i j k l hik hkj hjl hlN hcij hckl
    by_cases hsp : i = 0 ∧ l = N
    · obtain ⟨hi0, hlN'⟩ := hsp
      have hli : (fun p => c ((r + p) % N)) l = (fun p => c ((r + p) % N)) i := by
        rw [hi0, hlN']
        simp
      exact (hckl.trans hli).symm
    · have hd1 : 0 < k - i := by omega
      have hd12 : k - i < j - i := by omega
      have hd23 : j - i < l - i := by omega
      have hd3 : l - i < N := by omega
      have ha : (r + i) % N < N := Nat.mod_lt _ hN
      have hk_eq : (r + k) % N = ((r + i) % N + (k - i)) % N := by
        rw [Nat.mod_add_mod (r + i) N (k - i)]
        congr 1
        omega
      have hj_eq : (r + j) % N = ((r + i) % N + (j - i)) % N := by
        rw [Nat.mod_add_mod (r + i) N (j - i)]
        congr 1
        omega
      have hl_eq : (r + l) % N = ((r + i) % N + (l - i)) % N := by
        rw [Nat.mod_add_mod (r + i) N (l - i)]
        congr 1
        omega
      have hord := cyclic_order_four ha hd1 hd12 hd23 hd3
      have eN : (r + l) % N ≤ N := le_of_lt (Nat.mod_lt _ hN)
      have aN : (r + i) % N ≤ N := le_of_lt ha
      have bN : (r + k) % N ≤ N := le_of_lt (Nat.mod_lt _ hN)
      have dN : (r + j) % N ≤ N := le_of_lt (Nat.mod_lt _ hN)
      rcases hord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact h.eq_of_lt ((r + i) % N) ((r + j) % N) ((r + k) % N) ((r + l) % N)
          (by omega) (by omega) (by omega) (by omega) hcij hckl
      · have hbd := h.eq_of_lt ((r + k) % N) ((r + l) % N) ((r + j) % N) ((r + i) % N)
          (by omega) (by omega) (by omega) (by omega) hckl hcij.symm
        exact hcij.trans hbd.symm
      · have hde := h.eq_of_lt ((r + j) % N) ((r + i) % N) ((r + l) % N) ((r + k) % N)
          (by omega) (by omega) (by omega) (by omega) hcij.symm hckl.symm
        exact hcij.trans (hde.trans hckl.symm)
      · have hea := h.eq_of_lt ((r + l) % N) ((r + k) % N) ((r + i) % N) ((r + j) % N)
          (by omega) (by omega) (by omega) (by omega) hckl.symm hcij
        exact hea.symm.trans hckl.symm

private lemma mod_rotate_index (r i m N : ℕ) :
    (r + (i + m) % N) % N = ((r + i) % N + m) % N := by
  rw [Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1
  omega

private lemma isCyclicTarget_rotate (r i : ℕ) (b : Option V) :
    IsCyclicTarget (fun p => c ((r + p) % N)) N ℓ i b ↔
      IsCyclicTarget c N ℓ ((r + i) % N) b := by
  cases b with
  | none => rfl
  | some v =>
      simp only [IsCyclicTarget]
      constructor
      · rintro ⟨m, hm, hc, hlab, hmin⟩
        refine ⟨m, hm, ?_, ?_, ?_⟩
        · rw [← mod_rotate_index r i m N]
          exact hc
        · exact hlab
        · intro k hk
          have hk' := hmin k hk
          rw [mod_rotate_index r i k N] at hk'
          exact hk'
      · rintro ⟨m, hm, hc, hlab, hmin⟩
        refine ⟨m, hm, ?_, ?_, ?_⟩
        · rw [mod_rotate_index r i m N]
          exact hc
        · exact hlab
        · intro k hk
          have hk' := hmin k hk
          rw [mod_rotate_index r i k N]
          exact hk'

private lemma graph_forward {r : ℕ} (hN : 0 < N)
    (hG : IsCyclicCornerGraph (fun p => c ((r + p) % N)) N ℓ G) :
    IsCyclicCornerGraph c N ℓ G := by
  intro a b
  rw [hG a b]
  constructor
  · rintro ⟨i, hiN, h⟩
    refine ⟨(r + i) % N, Nat.mod_lt _ hN, ?_⟩
    rcases h with ⟨ha, ht⟩ | ⟨hb, ht⟩
    · left
      refine ⟨?_, ?_⟩
      · exact ha
      · exact (isCyclicTarget_rotate (c := c) (N := N) (ℓ := ℓ) r i b).mp ht
    · right
      refine ⟨?_, ?_⟩
      · exact hb
      · exact (isCyclicTarget_rotate (c := c) (N := N) (ℓ := ℓ) r i a).mp ht
  · rintro ⟨j, hjN, h⟩
    obtain ⟨i, hiN, hij⟩ := exists_offset_mod_eq (r := r) hN hjN
    refine ⟨i, hiN, ?_⟩
    rcases h with ⟨ha, ht⟩ | ⟨hb, ht⟩
    · left
      refine ⟨?_, ?_⟩
      · simpa [hij] using ha
      · exact (isCyclicTarget_rotate (c := c) (N := N) (ℓ := ℓ) r i b).mpr
          (by simpa [hij] using ht)
    · right
      refine ⟨?_, ?_⟩
      · simpa [hij] using hb
      · exact (isCyclicTarget_rotate (c := c) (N := N) (ℓ := ℓ) r i a).mpr
          (by simpa [hij] using ht)

private lemma graph_backward {r : ℕ} (hN : 0 < N)
    (hG : IsCyclicCornerGraph c N ℓ G) :
    IsCyclicCornerGraph (fun p => c ((r + p) % N)) N ℓ G := by
  intro a b
  rw [hG a b]
  constructor
  · rintro ⟨j, hjN, h⟩
    obtain ⟨i, hiN, hij⟩ := exists_offset_mod_eq (r := r) hN hjN
    refine ⟨i, hiN, ?_⟩
    rcases h with ⟨ha, ht⟩ | ⟨hb, ht⟩
    · left
      refine ⟨?_, ?_⟩
      · simpa [hij] using ha
      · exact (isCyclicTarget_rotate (c := c) (N := N) (ℓ := ℓ) r i b).mpr
          (by simpa [hij] using ht)
    · right
      refine ⟨?_, ?_⟩
      · simpa [hij] using hb
      · exact (isCyclicTarget_rotate (c := c) (N := N) (ℓ := ℓ) r i a).mpr
          (by simpa [hij] using ht)
  · rintro ⟨i, hiN, h⟩
    refine ⟨(r + i) % N, Nat.mod_lt _ hN, ?_⟩
    rcases h with ⟨ha, ht⟩ | ⟨hb, ht⟩
    · left
      refine ⟨?_, ?_⟩
      · exact ha
      · exact (isCyclicTarget_rotate (c := c) (N := N) (ℓ := ℓ) r i b).mp ht
    · right
      refine ⟨?_, ?_⟩
      · exact hb
      · exact (isCyclicTarget_rotate (c := c) (N := N) (ℓ := ℓ) r i a).mp ht

/-- The graph drawn from the corners in cyclic order does not depend on the first corner. -/
theorem isCyclicCornerGraph_rotate_iff (h : IsLabelledContour c N ℓ) (hN : 0 < N) (r : ℕ) :
    IsCyclicCornerGraph (fun p => c ((r + p) % N)) N ℓ G ↔ IsCyclicCornerGraph c N ℓ G := by
  have _ := h
  exact ⟨graph_forward hN, graph_backward hN⟩

private lemma labelImage_nonempty (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) :
    ((Finset.range (N + 1)).image (fun q => ℓ (c q))).Nonempty := by
  refine ⟨ℓ (c 0), ?_⟩
  exact Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N), rfl⟩

private noncomputable def minLabel (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) : ℤ :=
  Finset.min' ((Finset.range (N + 1)).image (fun q => ℓ (c q)))
    (labelImage_nonempty c N ℓ)

private lemma minLabel_le (h : IsLabelledContour c N ℓ) (v : V) :
    minLabel c N ℓ ≤ ℓ v := by
  obtain ⟨q, hq, rfl⟩ := h.exists_eq v
  unfold minLabel
  apply Finset.min'_le
  exact Finset.mem_image.mpr
    ⟨q, Finset.mem_range.mpr (Nat.lt_succ_of_le hq), rfl⟩

private lemma minLabel_mem (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) :
    ∃ q ≤ N, ℓ (c q) = minLabel c N ℓ := by
  have hmem := Finset.min'_mem ((Finset.range (N + 1)).image (fun q => ℓ (c q)))
    (labelImage_nonempty c N ℓ)
  obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hmem
  exact ⟨q, Nat.le_of_lt_succ (Finset.mem_range.mp hq), hqeq⟩

private noncomputable def extLabel (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) : Option V → ℤ
  | some v => ℓ v
  | none => minLabel c N ℓ - 1

private lemma target_extLabel (h : IsLabelledContour c N ℓ) {i : ℕ} {y : Option V}
    (ht : IsCyclicTarget c N ℓ i y) :
    |extLabel c N ℓ (some (c i)) - extLabel c N ℓ y| = 1 := by
  cases y with
  | none =>
      have hleall : ∀ v, ℓ (c i) ≤ ℓ v := ht
      have hmin1 : minLabel c N ℓ ≤ ℓ (c i) := minLabel_le h (c i)
      obtain ⟨q, _, hqeq⟩ := minLabel_mem c N ℓ
      have hmin2 : ℓ (c i) ≤ minLabel c N ℓ := by
        rw [← hqeq]
        exact hleall (c q)
      have hci : ℓ (c i) = minLabel c N ℓ := le_antisymm hmin2 hmin1
      simp only [extLabel, hci]
      have hsub : minLabel c N ℓ - (minLabel c N ℓ - 1) = 1 := by omega
      rw [hsub, abs_one]
  | some v =>
      obtain ⟨m, hm, hc, hlab, hmin⟩ := ht
      have hv : ℓ v = ℓ (c i) - 1 := hlab
      simp only [extLabel, hv]
      have hsub : ℓ (c i) - (ℓ (c i) - 1) = 1 := by omega
      rw [hsub, abs_one]

private lemma adj_extLabel (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) {x y : Option V} (hxy : G.Adj x y) :
    |extLabel c N ℓ x - extLabel c N ℓ y| = 1 := by
  rcases (hG x y).mp hxy with ⟨i, hiN, h⟩
  rcases h with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
  · exact target_extLabel h ht
  · rw [abs_sub_comm]
    exact target_extLabel h ht

private lemma walk_abs_le (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) {x y : Option V} (p : G.Walk x y) :
    |extLabel c N ℓ x - extLabel c N ℓ y| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hxy p ih =>
      have hstep : |extLabel c N ℓ u - extLabel c N ℓ v| = 1 :=
        adj_extLabel h hG hxy
      have htri : |extLabel c N ℓ u - extLabel c N ℓ w| ≤
          |extLabel c N ℓ u - extLabel c N ℓ v| +
            |extLabel c N ℓ v - extLabel c N ℓ w| := by
        simpa using abs_sub_le (extLabel c N ℓ u) (extLabel c N ℓ v)
          (extLabel c N ℓ w)
      have hlen : (SimpleGraph.Walk.cons hxy p).length = p.length + 1 :=
        SimpleGraph.Walk.length_cons hxy p
      rw [hlen]
      calc |extLabel c N ℓ u - extLabel c N ℓ w|
        _ ≤ |extLabel c N ℓ u - extLabel c N ℓ v| +
              |extLabel c N ℓ v - extLabel c N ℓ w| := htri
        _ = 1 + |extLabel c N ℓ v - extLabel c N ℓ w| := by rw [hstep]
        _ ≤ 1 + p.length := by omega
        _ = p.length + 1 := by omega

private lemma reachable_abs_le (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) {x y : Option V} (hr : G.Reachable x y) :
    |extLabel c N ℓ x - extLabel c N ℓ y| ≤ G.dist x y := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [← hp]
  exact walk_abs_le h hG p

private lemma exists_first_drop (h : IsLabelledContour c N ℓ) {p j : ℕ}
    (hpj : p < j) (hj : j ≤ N) (hlt : ℓ (c j) < ℓ (c p)) :
    ∃ q, p < q ∧ q ≤ j ∧ ℓ (c q) = ℓ (c p) - 1 ∧
      ∀ k, p ≤ k → k < q → ℓ (c p) ≤ ℓ (c k) := by
  have hex : ∃ q, p < q ∧ q ≤ j ∧ ℓ (c q) ≤ ℓ (c p) - 1 :=
    ⟨j, hpj, le_rfl, by omega⟩
  set q := Nat.find hex with hqdef
  have hq := Nat.find_spec hex
  have hqgt : p < q := hq.1
  have hqle : q ≤ j := hq.2.1
  have hqle' : ℓ (c q) ≤ ℓ (c p) - 1 := hq.2.2
  have hmin : ∀ k, p ≤ k → k < q → ℓ (c p) ≤ ℓ (c k) := by
    intro k hpk hkq
    by_contra hnot
    have hlt' : ℓ (c k) ≤ ℓ (c p) - 1 := by omega
    have hpk' : p < k := by
      rcases lt_or_eq_of_le hpk with hlt2 | hpeq
      · exact hlt2
      · rw [hpeq] at hlt'
        omega
    have hkS : p < k ∧ k ≤ j ∧ ℓ (c k) ≤ ℓ (c p) - 1 :=
      ⟨hpk', by omega, hlt'⟩
    have hle := Nat.find_min' hex hkS
    omega
  have hstep : |ℓ (c q) - ℓ (c (q - 1))| ≤ 1 := by
    have hsub : q - 1 + 1 = q := by omega
    have := h.abs_sub_le (q - 1) (by omega : q - 1 < N)
    rwa [hsub] at this
  have hprev : ℓ (c p) ≤ ℓ (c (q - 1)) := hmin (q - 1) (by omega) (by omega)
  have hqeq : ℓ (c q) = ℓ (c p) - 1 := by
    have hstep := abs_le.mp hstep
    omega
  exact ⟨q, hqgt, hqle, hqeq, hmin⟩

private lemma isCyclicTarget_of_drop (h : IsLabelledContour c N ℓ) {p q : ℕ}
    (hpq : p < q) (hqN : q ≤ N) (hqeq : ℓ (c q) = ℓ (c p) - 1)
    (hmin : ∀ k, p ≤ k → k < q → ℓ (c p) ≤ ℓ (c k)) :
    IsCyclicTarget c N ℓ p (some (c q)) := by
  refine ⟨q - p, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have hsum : p + (q - p) = q := by omega
    rw [hsum, c_mod h hqN]
  · exact hqeq
  · intro k hk
    have hkq : p + k < q := by omega
    have hkN : p + k < N := lt_of_lt_of_le hkq hqN
    rw [Nat.mod_eq_of_lt hkN]
    exact hmin (p + k) (by omega) hkq

private lemma exists_walk_length (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) {p j : ℕ} (hpj : p ≤ j) (hj : j ≤ N)
    (hlt : ∀ k, p ≤ k → k < j → ℓ (c j) < ℓ (c k)) :
    ∃ W : G.Walk (some (c p)) (some (c j)),
      (W.length : ℤ) = ℓ (c p) - ℓ (c j) := by
  suffices H : ∀ d p j, j - p = d → p ≤ j → j ≤ N →
      (∀ k, p ≤ k → k < j → ℓ (c j) < ℓ (c k)) →
      ∃ W : G.Walk (some (c p)) (some (c j)),
        (W.length : ℤ) = ℓ (c p) - ℓ (c j) by
    exact H (j - p) p j rfl hpj hj hlt
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      intro p j hd hpj hj hlt
      by_cases heq : p = j
      · subst j
        refine ⟨SimpleGraph.Walk.nil, ?_⟩
        simp
      · have hpj' : p < j := lt_of_le_of_ne hpj heq
        have hltdrop : ℓ (c j) < ℓ (c p) := hlt p le_rfl hpj'
        obtain ⟨q, hpq, hqj, hqeq, hmin⟩ := exists_first_drop h hpj' hj hltdrop
        have htgt : IsCyclicTarget c N ℓ p (some (c q)) :=
          isCyclicTarget_of_drop h hpq (le_trans hqj hj) hqeq hmin
        have hadj : G.Adj (some (c p)) (some (c q)) := by
          rw [hG]
          refine ⟨p, ?_, Or.inl ⟨rfl, htgt⟩⟩
          omega
        have hlt2 : ∀ k, q ≤ k → k < j → ℓ (c j) < ℓ (c k) := by
          intro k hqk hkj
          exact hlt k (le_trans (le_of_lt hpq) hqk) hkj
        have hdiff : j - q < d := by omega
        obtain ⟨W, hW⟩ := ih (j - q) hdiff q j rfl hqj hj hlt2
        refine ⟨SimpleGraph.Walk.cons hadj W, ?_⟩
        rw [SimpleGraph.Walk.length_cons]
        simp only [Nat.cast_add, Nat.cast_one]
        omega

namespace IsCyclicCornerGraph

/-- **The simple geodesic drawn from a corner.** If the label of the corner `j` is less than
all labels met from the corner `p` to the corner `j`, then the distance of the two vertices is the
difference of their labels. -/
theorem dist_eq_sub (h : IsLabelledContour c N ℓ) (hG : IsCyclicCornerGraph c N ℓ G)
    {p j : ℕ} (hpj : p ≤ j) (hj : j ≤ N)
    (hlt : ∀ k, p ≤ k → k < j → ℓ (c j) < ℓ (c k)) :
    (G.dist (some (c p)) (some (c j)) : ℤ) = ℓ (c p) - ℓ (c j) := by
  obtain ⟨W, hW⟩ := exists_walk_length h hG hpj hj hlt
  have hle : (G.dist (some (c p)) (some (c j)) : ℤ) ≤ ℓ (c p) - ℓ (c j) := by
    have hd : G.dist (some (c p)) (some (c j)) ≤ W.length := SimpleGraph.dist_le W
    omega
  have hr : G.Reachable (some (c p)) (some (c j)) := W.reachable
  have hlow := reachable_abs_le h hG hr
  have hlow' : ℓ (c p) - ℓ (c j) ≤ (G.dist (some (c p)) (some (c j)) : ℤ) :=
    le_trans (le_abs_self _) hlow
  exact le_antisymm hle hlow'

end IsCyclicCornerGraph

private lemma arc_of_target (h : IsLabelledContour c N ℓ)
    (h0 : ∀ v, ℓ (c 0) ≤ ℓ v) {i : ℕ} (hiN : i < N) {v : V}
    (ht : IsCyclicTarget c N ℓ i (some v)) :
    ∃ j, i < j ∧ j ≤ N ∧ c j = v ∧ ℓ v = ℓ (c i) - 1 ∧
      ∀ k, i ≤ k → k < j → ℓ (c i) ≤ ℓ (c k) := by
  obtain ⟨m, hm, hc, hlab, hmin⟩ := ht
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  by_cases hwrap : i + m ≤ N
  · refine ⟨i + m, by omega, hwrap, ?_, hlab, ?_⟩
    · rw [← hc]
      exact (c_mod h hwrap).symm
    · intro k hik hkj
      have hkm : k - i < m := by omega
      have hki : i + (k - i) = k := by omega
      have hmod : (i + (k - i)) % N = k := by
        rw [hki, Nat.mod_eq_of_lt (by omega : k < N)]
      have := hmin (k - i) hkm
      rwa [hmod] at this
  · have hk : N - i < m := by omega
    have hkpos : 0 < N - i := by omega
    have hmod : (i + (N - i)) % N = 0 := by
      have hsum : i + (N - i) = N := by omega
      rw [hsum, Nat.mod_self]
    have hci_le := hmin (N - i) hk
    rw [hmod] at hci_le
    have h0v := h0 v
    omega

private lemma arc_between (h : IsLabelledContour c N ℓ)
    (h0 : ∀ v, ℓ (c 0) ≤ ℓ v) (hG : IsCyclicCornerGraph c N ℓ G) {u v : V}
    (hadj : G.Adj (some u) (some v)) :
    (∃ i j, i < j ∧ j ≤ N ∧ c i = u ∧ c j = v ∧ IsCyclicTarget c N ℓ i (some v) ∧
      ℓ v = ℓ (c i) - 1 ∧ ∀ k, i ≤ k → k < j → ℓ (c i) ≤ ℓ (c k)) ∨
    (∃ i j, i < j ∧ j ≤ N ∧ c i = v ∧ c j = u ∧ IsCyclicTarget c N ℓ i (some u) ∧
      ℓ u = ℓ (c i) - 1 ∧ ∀ k, i ≤ k → k < j → ℓ (c i) ≤ ℓ (c k)) := by
  rcases (hG (some u) (some v)).mp hadj with ⟨i, hiN, h⟩
  rcases h with ⟨hu, ht⟩ | ⟨hv, ht⟩
  · have hcu : c i = u := (Option.some.inj hu).symm
    obtain ⟨j, hij, hjN, hcj, hlab, hmin⟩ := arc_of_target h h0 hiN ht
    left
    refine ⟨i, j, hij, hjN, hcu, hcj, ht, hlab, hmin⟩
  · have hcv : c i = v := (Option.some.inj hv).symm
    obtain ⟨j, hij, hjN, hcj, hlab, hmin⟩ := arc_of_target h h0 hiN ht
    right
    refine ⟨i, j, hij, hjN, hcv, hcj, ht, hlab, hmin⟩

private lemma dist_eq_sub_of_arc (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) {i j p : ℕ}
    (hj : j ≤ N) (hip : i < p) (hpj : p ≤ j)
    (hlab : ℓ (c j) = ℓ (c i) - 1)
    (hmin : ∀ k, i ≤ k → k < j → ℓ (c i) ≤ ℓ (c k)) :
    (G.dist (some (c p)) (some (c j)) : ℤ) = ℓ (c p) - ℓ (c j) := by
  apply IsCyclicCornerGraph.dist_eq_sub h hG hpj hj
  intro k hpk hkj
  have hik : i ≤ k := le_trans (le_of_lt hip) hpk
  have hle := hmin k hik hkj
  omega

private lemma gamma_ne_w {a p b k : ℕ}
    (hap : a ≤ p) (hpb : p ≤ b) (hab : c a = c b)
    {γ : ℕ → V}
    (hlow : ∀ q q', a ≤ q → q ≤ p → p ≤ q' → q' ≤ b → c q = c q' →
      ∀ i ≤ k, ℓ (γ i) < ℓ (c q))
    {i : ℕ} (hi : i ≤ k) : γ i ≠ c a := by
  intro heq
  have hlt := hlow a b le_rfl hap hpb le_rfl hab i hi
  rw [heq] at hlt
  exact lt_irrefl _ hlt

private lemma positions_of_mem (h : IsLabelledContour c N ℓ) {a b : ℕ}
    (hablt : a < b) (hb : b ≤ N) (hab : c a = c b) {v : V} (hv : v ≠ c a)
    {r : ℕ} (hr : c r = v) (har : a ≤ r) (hrb : r ≤ b) :
    ∀ q ≤ N, c q = v → a < q ∧ q < b := by
  intro q hqN hq
  constructor
  · by_contra hnot
    have hqle : q ≤ a := by omega
    rcases lt_or_eq_of_le hqle with hqa | hqa
    · by_cases hra : r = a
      · exact hv (by rw [← hr, hra])
      · by_cases hrb' : r = b
        · exact hv (by rw [← hr, hrb']; exact hab.symm)
        · have hra' : a < r := by omega
          have hrb'' : r < b := by omega
          have heq := h.eq_of_lt q r a b hqa hra' hrb'' hb (hq.trans hr.symm) hab
          exact hv (hq.symm.trans heq)
    · exact hv (by rw [← hq, hqa])
  · by_contra hnot
    have hqb : b ≤ q := by omega
    rcases lt_or_eq_of_le hqb with hbq | hbeq
    · by_cases hra : r = a
      · exact hv (by rw [← hr, hra])
      · by_cases hrb' : r = b
        · exact hv (by rw [← hr, hrb']; exact hab.symm)
        · have hra' : a < r := by omega
          have hrb'' : r < b := by omega
          have heq := h.eq_of_lt a b r q hra' hrb'' hbq hqN hab (hr.trans hq.symm)
          exact hv (hr.symm.trans heq.symm)
    · exact hv (hq.symm.trans (by rw [← hbeq]; exact hab.symm))

private lemma straddle_lt (h : IsLabelledContour c N ℓ) {a p b k : ℕ}
    (hap : a ≤ p) (hpb : p ≤ b) (hb : b ≤ N) (hablt : a < b) (hab : c a = c b)
    {γ : ℕ → V}
    (hlow : ∀ q q', a ≤ q → q ≤ p → p ≤ q' → q' ≤ b → c q = c q' →
      ∀ i ≤ k, ℓ (γ i) < ℓ (c q))
    {i : ℕ} (hik : i ≤ k)
    {r s : ℕ} (hrN : r ≤ N) (hsN : s ≤ N) (hrv : c r = γ i) (hsv : c s = γ i)
    (hrp : r ≤ p) (hps : p ≤ s) :
    r < a ∧ b < s ∧ p < s := by
  have hne : γ i ≠ c a := gamma_ne_w hap hpb hab hlow hik
  have hlowp : ℓ (γ i) < ℓ (c p) := hlow p p hap le_rfl le_rfl hpb rfl i hik
  have hrp_lt : r < p := by
    rcases lt_or_eq_of_le hrp with hlt | heq
    · exact hlt
    · rw [heq] at hrv
      rw [hrv] at hlowp
      exact (lt_irrefl _ hlowp).elim
  have hps_lt : p < s := by
    rcases lt_or_eq_of_le hps with hlt | heq
    · exact hlt
    · rw [← heq] at hsv
      rw [hsv] at hlowp
      exact (lt_irrefl _ hlowp).elim
  by_cases hra : a ≤ r
  · have hrb : r < b := lt_of_lt_of_le hrp_lt hpb
    have hall := positions_of_mem h hablt hb hab hne hrv hra (le_of_lt hrb)
    have hs_pos := hall s hsN hsv
    have hlt := hlow r s hra (le_of_lt hrp_lt) (le_of_lt hps_lt) (le_of_lt hs_pos.2)
      (hrv.trans hsv.symm) i hik
    rw [hrv] at hlt
    exact (lt_irrefl _ hlt).elim
  · have hra' : r < a := by omega
    have hsb : b < s := by
      by_contra hnot
      have hsle : s ≤ b := by omega
      have hsa : a ≤ s := le_trans hap hps
      have hall := positions_of_mem h hablt hb hab hne hsv hsa hsle
      have hr_pos := hall r hrN hrv
      omega
    exact ⟨hra', hsb, hps_lt⟩

private lemma side_left (h : IsLabelledContour c N ℓ) {a p b k : ℕ}
    (hap : a ≤ p) (hpb : p ≤ b) (hb : b ≤ N) (hablt : a < b) (hab : c a = c b)
    {γ : ℕ → V}
    (hlow : ∀ q q', a ≤ q → q ≤ p → p ≤ q' → q' ≤ b → c q = c q' →
      ∀ i ≤ k, ℓ (γ i) < ℓ (c q))
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hi : ∀ i, 1 ≤ i → i ≤ k → ∀ q ≤ N, c q = γ i → ∃ q' ≤ q, c q' = c a) :
    (∀ q ≤ N, c q = γ i → q < p) ∨ (∀ q ≤ N, c q = γ i → p < q) := by
  have hne : γ i ≠ c a := gamma_ne_w hap hpb hab hlow hik
  have no_straddle : ∀ r s, r ≤ N → s ≤ N → c r = γ i → c s = γ i →
      r ≤ p → p ≤ s → False := by
    intro r s hrN hsN hrv hsv hrp hps
    obtain ⟨hra, hsb, hps_lt⟩ := straddle_lt h hap hpb hb hablt hab hlow hik
      hrN hsN hrv hsv hrp hps
    obtain ⟨q'', hq''le, hq''eq⟩ := hi i hi1 hik r hrN hrv
    by_cases hq''r : q'' = r
    · exact hne (hrv.symm.trans (hq''r ▸ hq''eq))
    · have hq''lt : q'' < r := lt_of_le_of_ne hq''le hq''r
      have has : a < s := lt_of_le_of_lt hap hps_lt
      have heq := h.eq_of_lt q'' a r s hq''lt hra has hsN hq''eq (hrv.trans hsv.symm)
      have hca : c a = γ i := (hq''eq.symm.trans heq).trans hrv
      exact hne hca.symm
  by_cases hs : ∃ q ≤ N, c q = γ i ∧ q ≤ p
  · left
    intro q hqN hq
    by_contra hnot
    have hpq : p ≤ q := by omega
    obtain ⟨s, hsN, hsv, hsp⟩ := hs
    exact no_straddle s q hsN hqN hsv hq hsp hpq
  · right
    intro q hqN hq
    by_contra hnot
    have hqp : q ≤ p := by omega
    exact hs ⟨q, hqN, hq, hqp⟩

private lemma side_right (h : IsLabelledContour c N ℓ) {a p b k : ℕ}
    (hap : a ≤ p) (hpb : p ≤ b) (hb : b ≤ N) (hablt : a < b) (hab : c a = c b)
    {γ : ℕ → V}
    (hlow : ∀ q q', a ≤ q → q ≤ p → p ≤ q' → q' ≤ b → c q = c q' →
      ∀ i ≤ k, ℓ (γ i) < ℓ (c q))
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hi : ∀ i, 1 ≤ i → i ≤ k → ∀ q ≤ N, c q = γ i →
      ∃ q', q ≤ q' ∧ q' ≤ N ∧ c q' = c a) :
    (∀ q ≤ N, c q = γ i → q < p) ∨ (∀ q ≤ N, c q = γ i → p < q) := by
  have hne : γ i ≠ c a := gamma_ne_w hap hpb hab hlow hik
  have no_straddle : ∀ r s, r ≤ N → s ≤ N → c r = γ i → c s = γ i →
      r ≤ p → p ≤ s → False := by
    intro r s hrN hsN hrv hsv hrp hps
    obtain ⟨hra, hsb, hps_lt⟩ := straddle_lt h hap hpb hb hablt hab hlow hik
      hrN hsN hrv hsv hrp hps
    obtain ⟨q'', hsq'', hq''N, hq''eq⟩ := hi i hi1 hik s hsN hsv
    by_cases hq''s : q'' = s
    · exact hne (hsv.symm.trans (hq''s ▸ hq''eq))
    · have hs_lt : s < q'' := lt_of_le_of_ne hsq'' (Ne.symm hq''s)
      have has : a < s := lt_of_le_of_lt hap hps_lt
      have heq := h.eq_of_lt r s a q'' hra has hs_lt hq''N
        (hrv.trans hsv.symm) hq''eq.symm
      exact hne (hrv.symm.trans heq)
  by_cases hs : ∃ q ≤ N, c q = γ i ∧ q ≤ p
  · left
    intro q hqN hq
    by_contra hnot
    have hpq : p ≤ q := by omega
    obtain ⟨s, hsN, hsv, hsp⟩ := hs
    exact no_straddle s q hsN hqN hsv hq hsp hpq
  · right
    intro q hqN hq
    by_contra hnot
    have hqp : q ≤ p := by omega
    exact hs ⟨q, hqN, hq, hqp⟩

private lemma descent {P : ℕ → Prop} : ∀ {k : ℕ}, 1 ≤ k → P k →
    (∀ i, 1 ≤ i → i ≤ k → P i) ∨
      ∃ m, 1 ≤ m ∧ m < k ∧ P (m + 1) ∧ ¬ P m := by
  intro k
  induction k with
  | zero =>
      intro hk hPk
      omega
  | succ n ih =>
      intro hk hPn
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst n
        left
        intro i hi1 hik
        have hieq : i = 1 := by omega
        subst i
        exact hPn
      · by_cases hP : P n
        · rcases ih hn hP with hall | ⟨m, hm1, hmn, hP1, hnot⟩
          · left
            intro i hi1 hik
            by_cases hile : i ≤ n
            · exact hall i hi1 hile
            · have hieq : i = n + 1 := by omega
              subst i
              exact hPn
          · right
            exact ⟨m, hm1, by omega, hP1, hnot⟩
        · right
          exact ⟨n, hn, by omega, hPn, hP⟩

private lemma gamma_label_eq (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) {k : ℕ} {γ : ℕ → V}
    (hγ : ∀ i j, i ≤ j → j ≤ k → G.dist (some (γ i)) (some (γ j)) = j - i)
    (hlabel : ℓ (γ k) = ℓ (γ 0) + (k : ℤ)) :
    ∀ i ≤ k, ℓ (γ i) = ℓ (γ 0) + (i : ℤ) := by
  intro i hik
  have hr0i : G.Reachable (some (γ 0)) (some (γ i)) := by
    by_cases hi0 : i = 0
    · subst i
      exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Reachable.of_dist_ne_zero
      rw [hγ 0 i (Nat.zero_le i) hik]
      omega
  have hrik : G.Reachable (some (γ i)) (some (γ k)) := by
    by_cases hik0 : i = k
    · subst i
      exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Reachable.of_dist_ne_zero
      rw [hγ i k hik le_rfl]
      omega
  have hlow1 := reachable_abs_le h hG hr0i
  have hlow2 := reachable_abs_le h hG hrik
  have hdist1 : ((G.dist (some (γ 0)) (some (γ i))) : ℤ) = (i : ℤ) := by
    rw [hγ 0 i (Nat.zero_le i) hik]
    simp
  have hdist2 : ((G.dist (some (γ i)) (some (γ k))) : ℤ) = ((k - i : ℕ) : ℤ) := by
    rw [hγ i k hik le_rfl]
  have hlow1' : |ℓ (γ i) - ℓ (γ 0)| ≤ (i : ℤ) := by
    rw [abs_sub_comm]
    simpa [extLabel, hdist1] using hlow1
  have hlow2' : |ℓ (γ i) - ℓ (γ k)| ≤ ((k - i : ℕ) : ℤ) := by
    simpa [extLabel, hdist2] using hlow2
  have hle1 : ℓ (γ i) - ℓ (γ 0) ≤ (i : ℤ) := le_trans (le_abs_self _) hlow1'
  have hle2 : ℓ (γ k) - ℓ (γ i) ≤ ((k - i : ℕ) : ℤ) := by
    have : ℓ (γ k) - ℓ (γ i) = -(ℓ (γ i) - ℓ (γ k)) := by omega
    rw [this]
    have hneg := neg_le_abs (ℓ (γ i) - ℓ (γ k))
    omega
  have hki : ((k - i : ℕ) : ℤ) = (k : ℤ) - (i : ℤ) := by
    have hikle : i ≤ k := hik
    omega
  omega

namespace IsCyclicCornerGraph

/-- **A geodesic that enters a subtree from the left.** Let the root have the least label, let
`w` be the vertex visited at the times `a < b`, let `p` be a corner between `a` and `b`, and let
`γ 0, …, γ k` be a geodesic of vertices of the tree with `γ 1` visited between `a` and `b`.
Suppose that `γ 0` is visited not later than the first visit of `w`, that the `γ i`, `i ≥ 1`, are
not visited before `w`, and that `γ k` is a descendant of `w` visited after `b` only. If the
labels on the path of the tree from `w` to `c p` are larger than all the labels of the geodesic,
then the simple geodesic drawn from the corner `p` meets the geodesic. -/
theorem exists_dist_le_of_left (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) (h0 : ∀ v, ℓ (c 0) ≤ ℓ v) {a p b k : ℕ}
    (hap : a ≤ p) (hpb : p ≤ b) (hb : b ≤ N) (hab : c a = c b) (hk : 1 ≤ k)
    {γ : ℕ → V}
    (hγ : ∀ i j, i ≤ j → j ≤ k → G.dist (some (γ i)) (some (γ j)) = j - i)
    (hlow : ∀ q q', a ≤ q → q ≤ p → p ≤ q' → q' ≤ b → c q = c q' →
      ∀ i ≤ k, ℓ (γ i) < ℓ (c q))
    (h₁ : ∃ q, a < q ∧ q < b ∧ c q = γ 1)
    (hu : ∃ q ≤ N, c q = γ 0 ∧ ∀ q' ≤ N, c q' = c a → q ≤ q')
    (hi : ∀ i, 1 ≤ i → i ≤ k → ∀ q ≤ N, c q = γ i → ∃ q' ≤ q, c q' = c a)
    (hy : ∀ q ≤ N, c q = γ k → b < q)
    (hy' : ∃ q q', q ≤ q' ∧ q' ≤ N ∧ c q = γ k ∧ c q' = c a) :
    ∃ i ≤ k, (G.dist (some (c p)) (some (γ i)) : ℤ) = ℓ (c p) - ℓ (γ i) := by
  obtain ⟨q1, haq1, hq1b, hq1γ1⟩ := h₁
  have hablt : a < b := by omega
  have hside : ∀ i, 1 ≤ i → i ≤ k →
      (∀ q ≤ N, c q = γ i → q < p) ∨ (∀ q ≤ N, c q = γ i → p < q) :=
    fun i hi1 hik => side_left h hap hpb hb hablt hab hlow hi1 hik hi
  have hPk : ∀ q ≤ N, c q = γ k → p < q := by
    intro q hqN hq
    exact lt_of_le_of_lt hpb (hy q hqN hq)
  have hdesc := descent (P := fun i => ∀ q ≤ N, c q = γ i → p < q) hk hPk
  rcases hdesc with hall | ⟨m, hm1, hmk, hPm1, hnPm⟩
  · have hpq1 : p < q1 := hall 1 le_rfl hk q1 (le_of_lt (lt_of_lt_of_le hq1b hb)) hq1γ1
    obtain ⟨q0, hq0N, hq0γ0, hq0min⟩ := hu
    have hpq0_a : q0 < a := by
      have hq0lea : q0 ≤ a := hq0min a (le_trans hap (le_trans hpb hb)) rfl
      have hne0 : γ 0 ≠ c a := gamma_ne_w hap hpb hab hlow (Nat.zero_le k)
      by_cases hq0a : q0 = a
      · exfalso
        exact hne0 (by rw [← hq0γ0, hq0a])
      · omega
    have hu_ne : γ 0 ≠ c a := gamma_ne_w hap hpb hab hlow (Nat.zero_le k)
    have hu_no_mem : ∀ q ≤ N, c q = γ 0 → ¬ (a ≤ q ∧ q ≤ b) := by
      intro q hqN hqu hmem
      have hallpos := positions_of_mem h hablt hb hab hu_ne hqu hmem.1 hmem.2
      have hq0pos := hallpos q0 hq0N hq0γ0
      omega
    have hpos1 : ∀ q ≤ N, c q = γ 1 → a < q ∧ q < b :=
      positions_of_mem h hablt hb hab
        (gamma_ne_w hap hpb hab hlow (by omega : 1 ≤ k)) hq1γ1 (le_of_lt haq1) (le_of_lt hq1b)
    have hadj01 : G.Adj (some (γ 0)) (some (γ 1)) := by
      have hdist : G.dist (some (γ 0)) (some (γ 1)) = 1 := by
        simpa using hγ 0 1 (Nat.zero_le 1) hk
      exact SimpleGraph.dist_eq_one_iff_adj.mp hdist
    rcases arc_between h h0 hG hadj01 with
      ⟨i, j, hij, hjN, hci, hcj, _ht, hlab, hmin⟩ |
      ⟨i, j, hij, hjN, hci, hcj, _ht, hlab, hmin⟩
    · have hiN : i ≤ N := le_trans (le_of_lt hij) hjN
      have hjpos := hpos1 j hjN hcj
      have hpj : p < j := hall 1 (by omega) hk j hjN hcj
      have hi_lt_a : i < a := by
        by_contra hnot
        have hai : a ≤ i := by omega
        exact hu_no_mem i hiN hci ⟨hai, by omega⟩
      have hip : i < p := lt_of_lt_of_le hi_lt_a hap
      refine ⟨1, hk, ?_⟩
      have hlabj : ℓ (c j) = ℓ (c i) - 1 := by rw [hcj]; exact hlab
      simpa [hcj] using
        dist_eq_sub_of_arc h hG hjN hip (le_of_lt hpj) hlabj hmin
    · have hiN : i ≤ N := le_trans (le_of_lt hij) hjN
      have hipos := hpos1 i hiN hci
      have hia : a < i := hipos.1
      have hja : a < j := lt_trans hia hij
      have hjb : b < j := by
        by_contra hnot
        have hjle : j ≤ b := by omega
        exact hu_no_mem j hjN hcj ⟨le_of_lt hja, hjle⟩
      have hw_lt_j : ∀ r ≤ N, c r = c a → r < j := by
        intro r hrN hrw
        by_contra hnot
        have hjr : j ≤ r := by omega
        rcases lt_or_eq_of_le hjr with hjlr | hjeq
        · have heq := h.eq_of_lt q0 j a r hpq0_a hja hjlr hrN
            (hq0γ0.trans hcj.symm) hrw.symm
          exact hu_ne (hq0γ0.symm.trans heq)
        · rw [← hjeq] at hrw
          rw [hcj] at hrw
          exact hu_ne hrw
      obtain ⟨y, r, hyr, hrN, hyγk, hrw⟩ := hy'
      have hyj : y < j := lt_of_le_of_lt hyr (hw_lt_j r hrN hrw)
      have hyN : y ≤ N := le_trans hyr hrN
      have hby : b < y := hy y hyN hyγk
      have hib : i < b := hipos.2
      have hiy : i < y := lt_trans hib hby
      have hlabj : ℓ (c j) = ℓ (c i) - 1 := by rw [hcj]; exact hlab
      have hlt_yj : ∀ t, y ≤ t → t < j → ℓ (c j) < ℓ (c t) := by
        intro t hyt htj
        have hit : i ≤ t := le_trans (le_of_lt hiy) hyt
        have hle := hmin t hit htj
        omega
      have hdist_yj : (G.dist (some (c y)) (some (c j)) : ℤ) = ℓ (c y) - ℓ (c j) :=
        dist_eq_sub h hG (le_of_lt hyj) hjN hlt_yj
      have hdist_yj' : (G.dist (some (γ k)) (some (γ 0)) : ℤ) =
          ℓ (γ k) - ℓ (γ 0) := by
        rw [← hyγk, ← hcj]
        exact hdist_yj
      have hdist0k : G.dist (some (γ 0)) (some (γ k)) = k := by
        simpa using hγ 0 k (Nat.zero_le k) le_rfl
      have hdistk0 : G.dist (some (γ k)) (some (γ 0)) = k := by
        rw [SimpleGraph.dist_comm]
        exact hdist0k
      have hlabel_k : ℓ (γ k) = ℓ (γ 0) + (k : ℤ) := by
        have := hdist_yj'
        rw [hdistk0] at this
        omega
      have hglabel : ∀ i ≤ k, ℓ (γ i) = ℓ (γ 0) + (i : ℤ) :=
        gamma_label_eq h hG hγ hlabel_k
      have hdir : ∀ i, i < k → ∃ s t, s < t ∧ t ≤ N ∧ c s = γ (i + 1) ∧
          c t = γ i ∧ ∀ q, s ≤ q → q < t → ℓ (c s) ≤ ℓ (c q) := by
        intro i hik
        have hadj : G.Adj (some (γ i)) (some (γ (i + 1))) := by
          rw [← SimpleGraph.dist_eq_one_iff_adj]
          have hdist := hγ i (i + 1) (by omega) (by omega)
          omega
        rcases arc_between h h0 hG hadj with
          ⟨s, t, hst, htN, hcs, hct, _htst, hlabst, hminst⟩ |
          ⟨s, t, hst, htN, hcs, hct, _htst, hlabst, hminst⟩
        · have hLi := hglabel i (le_of_lt hik)
          have hLi1 := hglabel (i + 1) (Nat.succ_le_of_lt hik)
          rw [hcs] at hlabst
          omega
        · refine ⟨s, t, hst, htN, hcs, hct, ?_⟩
          intro q hsq hqt
          simpa [hcs] using hminst q hsq hqt
      have hdown : ∀ n i, i + n = k → 1 ≤ i → ∀ q ≤ N, c q = γ i → b < q := by
        intro n
        induction n with
        | zero =>
            intro i hieq hi1 q hqN hq
            have hik : i = k := by omega
            subst i
            exact hy q hqN hq
        | succ n ih =>
            intro i hieq hi1 q hqN hq
            have hik : i < k := by omega
            have hnext : ∀ r ≤ N, c r = γ (i + 1) → b < r :=
              ih (i + 1) (by omega) (by omega)
            obtain ⟨s, t, hst, htN, hcs, hct, hminst⟩ := hdir i hik
            have hsb : b < s := hnext s (le_trans (le_of_lt hst) htN) hcs
            have htb : b < t := lt_trans hsb hst
            by_contra hnot
            have hqle : q ≤ b := by omega
            by_cases hqb : q = b
            · have hca : γ i = c a := by rw [← hq, hqb]; exact hab.symm
              exact (gamma_ne_w hap hpb hab hlow (le_of_lt hik)) hca
            · have hqltb : q < b := by omega
              obtain ⟨q'', hq''le, hq''eq⟩ := hi i hi1 (le_of_lt hik) q hqN hq
              by_cases hqq : q'' = q
              · have hca : γ i = c a := hq.symm.trans (hqq ▸ hq''eq)
                exact (gamma_ne_w hap hpb hab hlow (le_of_lt hik)) hca
              · have hq''lt : q'' < q := lt_of_le_of_ne hq''le hqq
                have heq := h.eq_of_lt q'' b q t hq''lt hqltb htb htN
                  (hq''eq.trans hab) (hq.trans hct.symm)
                have hca : c a = γ i := (hq''eq.symm.trans heq).trans hq
                exact (gamma_ne_w hap hpb hab hlow (le_of_lt hik)) hca.symm
      have hallb : ∀ q ≤ N, c q = γ 1 → b < q :=
        hdown (k - 1) 1 (by omega) (by omega)
      have hq1N : q1 ≤ N := le_of_lt (lt_of_lt_of_le hq1b hb)
      have := hallb q1 hq1N hq1γ1
      omega

  · have hm_neg : ∀ q ≤ N, c q = γ m → q < p := by
      rcases hside m hm1 (le_of_lt hmk) with hneg | hpos
      · exact hneg
      · exact (hnPm hpos).elim
    have hadj : G.Adj (some (γ m)) (some (γ (m + 1))) := by
      rw [← SimpleGraph.dist_eq_one_iff_adj]
      have hdist := hγ m (m + 1) (by omega) (by omega)
      omega
    rcases arc_between h h0 hG hadj with
      ⟨i, j, hij, hjN, hci, hcj, _ht, hlab, hmin⟩ |
      ⟨i, j, hij, hjN, hci, hcj, _ht, hlab, hmin⟩
    · have hiN : i ≤ N := le_trans (le_of_lt hij) hjN
      have hip : i < p := hm_neg i hiN hci
      have hpj : p ≤ j := le_of_lt (hPm1 j hjN hcj)
      refine ⟨m + 1, by omega, ?_⟩
      have hlabj : ℓ (c j) = ℓ (c i) - 1 := by rw [hcj]; exact hlab
      simpa [hcj] using dist_eq_sub_of_arc h hG hjN hip hpj hlabj hmin
    · have hiN : i ≤ N := le_trans (le_of_lt hij) hjN
      have hip : p < i := hPm1 i hiN hci
      have hjp : j < p := hm_neg j hjN hcj
      omega

/-- **A geodesic that enters a subtree from the right.** Let the root have the least label, let
`w` be the vertex visited at the times `a < b`, let `p` be a corner between `a` and `b`, and let
`γ 0, …, γ k` be a geodesic of vertices of the tree with `γ 1` visited between `a` and `b`.
Suppose that `γ 0` is visited not earlier than the last visit of `w`, that no edge is drawn to
`γ 1` from a corner of `γ 0` before `a`, that the `γ i`, `i ≥ 1`, are not visited after the last
visit of `w`, and that `γ k` is visited before `a` only. If the labels on the path of the tree
from `w` to `c p` are larger than all the labels of the geodesic, then the simple geodesic drawn
from the corner `p` meets the geodesic. -/
theorem exists_dist_le_of_right (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) (h0 : ∀ v, ℓ (c 0) ≤ ℓ v) {a p b k : ℕ}
    (hap : a ≤ p) (hpb : p ≤ b) (hb : b ≤ N) (hab : c a = c b) (hk : 1 ≤ k)
    {γ : ℕ → V}
    (hγ : ∀ i j, i ≤ j → j ≤ k → G.dist (some (γ i)) (some (γ j)) = j - i)
    (hlow : ∀ q q', a ≤ q → q ≤ p → p ≤ q' → q' ≤ b → c q = c q' →
      ∀ i ≤ k, ℓ (γ i) < ℓ (c q))
    (h₁ : ∃ q, a < q ∧ q < b ∧ c q = γ 1)
    (hu : ∃ q ≤ N, c q = γ 0 ∧ ∀ q' ≤ N, c q' = c a → q' ≤ q)
    (hu' : ∀ i < a, c i = γ 0 → ¬ IsCyclicTarget c N ℓ i (some (γ 1)))
    (hi : ∀ i, 1 ≤ i → i ≤ k → ∀ q ≤ N, c q = γ i →
      ∃ q', q ≤ q' ∧ q' ≤ N ∧ c q' = c a)
    (hy : ∀ q ≤ N, c q = γ k → q < a) :
    ∃ i ≤ k, (G.dist (some (c p)) (some (γ i)) : ℤ) = ℓ (c p) - ℓ (γ i) := by
  obtain ⟨q1, haq1, hq1b, hq1γ1⟩ := h₁
  have hablt : a < b := by omega
  have hside : ∀ i, 1 ≤ i → i ≤ k →
      (∀ q ≤ N, c q = γ i → q < p) ∨ (∀ q ≤ N, c q = γ i → p < q) :=
    fun i hi1 hik => side_right h hap hpb hb hablt hab hlow hi1 hik hi
  have hPk : ∀ q ≤ N, c q = γ k → q < p := by
    intro q hqN hq
    exact lt_of_lt_of_le (hy q hqN hq) hap
  have hdesc := descent (P := fun i => ∀ q ≤ N, c q = γ i → q < p) hk hPk
  rcases hdesc with hall | ⟨m, hm1, hmk, hPm1, hnPm⟩
  · have hq1p : q1 < p := hall 1 le_rfl hk q1 (le_of_lt (lt_of_lt_of_le hq1b hb)) hq1γ1
    obtain ⟨q0, hq0N, hq0γ0, hq0max⟩ := hu
    have hu_ne : γ 0 ≠ c a := gamma_ne_w hap hpb hab hlow (Nat.zero_le k)
    have hbq0 : b < q0 := by
      have hb_le : b ≤ q0 := hq0max b hb hab.symm
      by_cases hq0b : q0 = b
      · exfalso
        have : γ 0 = c a := by rw [← hq0γ0, hq0b]; exact hab.symm
        exact hu_ne this
      · omega
    have hu_no_mem : ∀ q ≤ N, c q = γ 0 → ¬ (a ≤ q ∧ q ≤ b) := by
      intro q hqN hqu hmem
      have hallpos := positions_of_mem h hablt hb hab hu_ne hqu hmem.1 hmem.2
      have hq0pos := hallpos q0 hq0N hq0γ0
      omega
    have hpos1 : ∀ q ≤ N, c q = γ 1 → a < q ∧ q < b :=
      positions_of_mem h hablt hb hab
        (gamma_ne_w hap hpb hab hlow (by omega : 1 ≤ k)) hq1γ1 (le_of_lt haq1)
        (le_of_lt hq1b)
    have hadj01 : G.Adj (some (γ 0)) (some (γ 1)) := by
      have hdist : G.dist (some (γ 0)) (some (γ 1)) = 1 := by
        simpa using hγ 0 1 (Nat.zero_le 1) hk
      exact SimpleGraph.dist_eq_one_iff_adj.mp hdist
    rcases arc_between h h0 hG hadj01 with
      ⟨i, j, hij, hjN, hci, hcj, ht, hlab, hmin⟩ |
      ⟨i, j, hij, hjN, hci, hcj, _ht, hlab, hmin⟩
    · have hiN : i ≤ N := le_trans (le_of_lt hij) hjN
      have hjpos := hpos1 j hjN hcj
      have hjp : j < p := hall 1 (by omega) hk j hjN hcj
      have hi_lt_a : i < a := by
        by_contra hnot
        have hai : a ≤ i := by omega
        exact hu_no_mem i hiN hci ⟨hai, by omega⟩
      exact (hu' i hi_lt_a hci ht).elim
    · have hiN : i ≤ N := le_trans (le_of_lt hij) hjN
      have hipos := hpos1 i hiN hci
      have hip : i < p := hall 1 (by omega) hk i hiN hci
      have hja : a < j := lt_trans hipos.1 hij
      have hjb : b < j := by
        by_contra hnot
        have hjle : j ≤ b := by omega
        exact hu_no_mem j hjN hcj ⟨le_of_lt hja, hjle⟩
      have hpj : p ≤ j := le_trans hpb (le_of_lt hjb)
      refine ⟨0, Nat.zero_le k, ?_⟩
      have hlabj : ℓ (c j) = ℓ (c i) - 1 := by rw [hcj]; exact hlab
      simpa [hcj] using dist_eq_sub_of_arc h hG hjN hip hpj hlabj hmin

  · have hm_pos : ∀ q ≤ N, c q = γ m → p < q := by
      rcases hside m hm1 (le_of_lt hmk) with hneg | hpos
      · exact (hnPm hneg).elim
      · exact hpos
    have hadj : G.Adj (some (γ m)) (some (γ (m + 1))) := by
      rw [← SimpleGraph.dist_eq_one_iff_adj]
      have hdist := hγ m (m + 1) (by omega) (by omega)
      omega
    rcases arc_between h h0 hG hadj with
      ⟨i, j, hij, hjN, hci, hcj, _ht, hlab, hmin⟩ |
      ⟨i, j, hij, hjN, hci, hcj, _ht, hlab, hmin⟩
    · have hiN : i ≤ N := le_trans (le_of_lt hij) hjN
      have hip : p < i := hm_pos i hiN hci
      have hjp : j < p := hPm1 j hjN hcj
      omega
    · have hiN : i ≤ N := le_trans (le_of_lt hij) hjN
      have hip : i < p := hPm1 i hiN hci
      have hpj : p ≤ j := le_of_lt (hm_pos j hjN hcj)
      refine ⟨m, le_of_lt hmk, ?_⟩
      have hlabj : ℓ (c j) = ℓ (c i) - 1 := by rw [hcj]; exact hlab
      simpa [hcj] using dist_eq_sub_of_arc h hG hjN hip hpj hlabj hmin
end IsCyclicCornerGraph

end BrownianMap

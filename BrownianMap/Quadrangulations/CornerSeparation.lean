/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.SeparatedTable
public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.LateralCrossing
public import BrownianMap.Quadrangulations.TreeContour
import all BrownianMap.Quadrangulations.CornerTable

/-!
# Separation of the walks of the corner graph by two corners

A walk of the cyclic corner graph of a labelled contour from a corner between `p₁` and `p₂` to a
corner not strictly between them, which avoids the extra vertex, visits a vertex whose distance from
`p₁` or from `p₂` is the difference of the labels, or a vertex of `p₁`, of `p₂`, or visited both
between and outside them.

This file states separation by two corners for labelled contours and deduces the separation
property for the tables of heights, labels and distances of trees with increments.
-/

@[expose] public section

open BGW

namespace BrownianMap

variable {V : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ} {G : SimpleGraph (Option V)}

private lemma contour_mod_eq (h : IsLabelledContour c N ℓ) {q : ℕ} (hq : q ≤ N) :
    c (q % N) = c q := by
  rcases lt_or_eq_of_le hq with hlt | rfl
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [Nat.mod_self]
    exact h.last.symm

private lemma dist_eq_sub_of_cycle (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) (hN : 0 < N) {q m P : ℕ}
    (hmN : m ≤ N) (hqP : q < P) (hPm : P ≤ q + m)
    (hlabel : ℓ (c ((q + m) % N)) = ℓ (c q) - 1)
    (hmin : ∀ k < m, ℓ (c q) ≤ ℓ (c ((q + k) % N))) :
    (G.dist (some (c (P % N))) (some (c ((q + m) % N))) : ℤ) =
      ℓ (c (P % N)) - ℓ (c ((q + m) % N)) := by
  let c' : ℕ → V := fun p => c ((P + p) % N)
  have hrot : IsLabelledContour c' N ℓ := h.rotate hN P
  have hG' : IsCyclicCornerGraph c' N ℓ G :=
    (isCyclicCornerGraph_rotate_iff h hN P).mpr hG
  have hm'le : q + m - P ≤ N := by omega
  have hm'eq : P + (q + m - P) = q + m := by omega
  have hlt : ∀ k, 0 ≤ k → k < q + m - P → ℓ (c' (q + m - P)) < ℓ (c' k) := by
    intro k _ hk
    have hk' : P - q + k < m := by omega
    have hsum : P + k = q + (P - q + k) := by omega
    have hle := hmin (P - q + k) hk'
    have hc'k : c' k = c ((q + (P - q + k)) % N) := by
      simp only [c', hsum]
    have hc'm : c' (q + m - P) = c ((q + m) % N) := by
      simp only [c', hm'eq]
    rw [hc'm, hc'k]
    omega
  have hres := IsCyclicCornerGraph.dist_eq_sub hrot hG' (Nat.zero_le (q + m - P)) hm'le hlt
  simpa only [c', Nat.add_zero, hm'eq] using hres

/-- **Separation by two corners**, for a labelled contour. A walk that starts at the vertex of a
corner between `p₁` and `p₂`, ends at the vertex of a corner that is not strictly between them, and
avoids the extra vertex, visits the vertex of a corner `k` such that the distance from the vertex
of `p₁` to it is the difference of their labels, or that from the vertex of `p₂` is, or `k` is a
corner between `p₁` and `p₂` whose vertex is that of `p₁`, that of `p₂`, or is also visited
outside. -/
theorem IsCyclicCornerGraph.exists_mem_support_of_separated (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) {p₁ p₂ i j : ℕ} (h₁ : p₁ ≤ i) (h₂ : i ≤ p₂)
    (hp : p₂ ≤ N) (hj : j ≤ N) (hj' : j ≤ p₁ ∨ p₂ ≤ j)
    (ω : G.Walk (some (c i)) (some (c j))) (hω : none ∉ ω.support) :
    ∃ k ≤ N, some (c k) ∈ ω.support ∧
      ((G.dist (some (c p₁)) (some (c k)) : ℤ) = ℓ (c p₁) - ℓ (c k) ∨
        (G.dist (some (c p₂)) (some (c k)) : ℤ) = ℓ (c p₂) - ℓ (c k) ∨
          (p₁ ≤ k ∧ k ≤ p₂ ∧
            (c k = c p₁ ∨ c k = c p₂ ∨
              ∃ k' ≤ N, (k' < p₁ ∨ p₂ < k') ∧ c k' = c k))) := by
  have hstart : some (c i) ∈ ω.support := ω.start_mem_support
  have hend : some (c j) ∈ ω.support := ω.end_mem_support
  by_cases hi1 : i = p₁
  · subst i
    refine ⟨p₁, by omega, hstart, ?_⟩
    right; right
    exact ⟨le_rfl, h₂, Or.inl rfl⟩
  by_cases hi2 : i = p₂
  · subst i
    refine ⟨p₂, by omega, hstart, ?_⟩
    right; right
    exact ⟨h₁, le_rfl, Or.inr (Or.inl rfl)⟩
  by_cases hj1 : j = p₁
  · subst j
    refine ⟨p₁, by omega, hend, ?_⟩
    right; right
    exact ⟨le_rfl, le_trans h₁ h₂, Or.inl rfl⟩
  by_cases hj2 : j = p₂
  · subst j
    refine ⟨p₂, by omega, hend, ?_⟩
    right; right
    exact ⟨le_trans h₁ h₂, le_rfl, Or.inr (Or.inl rfl)⟩
  have hp₁i : p₁ < i := by omega
  have hip₂ : i < p₂ := by omega
  have hjp : j < p₁ ∨ p₂ < j := by omega
  have hN : 0 < N := by omega
  have hp₁N : p₁ ≤ N := by omega
  by_cases hgood : ∃ k ≤ N, some (c k) ∈ ω.support ∧
      (p₁ ≤ k ∧ k ≤ p₂ ∧
        (c k = c p₁ ∨ c k = c p₂ ∨
          ∃ k' ≤ N, (k' < p₁ ∨ p₂ < k') ∧ c k' = c k))
  · obtain ⟨k, hkN, hks, hkg⟩ := hgood
    exact ⟨k, hkN, hks, Or.inr (Or.inr hkg)⟩
  have hne_p₁ : some (c p₁) ∉ ω.support := by
    intro hs
    exact hgood ⟨p₁, hp₁N, hs, le_rfl, le_trans h₁ h₂, Or.inl rfl⟩
  have hne_p₂ : some (c p₂) ∉ ω.support := by
    intro hs
    exact hgood ⟨p₂, hp, hs, le_trans h₁ h₂, le_rfl, Or.inr (Or.inl rfl)⟩
  have hcorner_not_ends : ∀ k, some (c k) ∈ ω.support → k ≠ p₁ ∧ k ≠ p₂ := by
    intro k hk
    constructor
    · intro hkp
      exact hne_p₁ (by rw [← hkp]; exact hk)
    · intro hkp
      exact hne_p₂ (by rw [← hkp]; exact hk)
  let S : Set (Option V) := {x | ∃ k, p₁ < k ∧ k < p₂ ∧ some (c k) = x}
  have hstartS : some (c i) ∈ S := ⟨i, hp₁i, hip₂, rfl⟩
  have hendS : some (c j) ∉ S := by
    rintro ⟨k, hk1, hk2, hkeq⟩
    have hk_supp : some (c k) ∈ ω.support := by
      rw [hkeq]; exact hend
    have hckj : c k = c j := Option.some.inj hkeq
    exact hgood ⟨k, by omega, hk_supp, le_of_lt hk1, le_of_lt hk2,
      Or.inr (Or.inr ⟨j, hj, hjp, hckj.symm⟩)⟩
  obtain ⟨d, hd_darts, hdfstS, hdsndS⟩ := ω.exists_boundary_dart S hstartS hendS
  have hfst_supp : d.fst ∈ ω.support := ω.dart_fst_mem_support_of_mem_darts hd_darts
  have hsnd_supp : d.snd ∈ ω.support := ω.dart_snd_mem_support_of_mem_darts hd_darts
  rcases d with ⟨⟨x, y⟩, hadj⟩
  change x ∈ ω.support at hfst_supp
  change y ∈ ω.support at hsnd_supp
  change x ∈ S at hdfstS
  change y ∉ S at hdsndS
  cases x with
  | none => exact absurd hfst_supp hω
  | some a =>
    cases y with
    | none => exact absurd hsnd_supp hω
    | some b =>
      obtain ⟨ka, hka1, hka2, hkeqa⟩ := hdfstS
      have hcka : c ka = a := Option.some.inj hkeqa
      have hka_supp : some (c ka) ∈ ω.support := by
        rw [hcka]; exact hfst_supp
      rw [hG (some a) (some b)] at hadj
      obtain ⟨q, hqN, hQ | hQ⟩ := hadj
      · obtain ⟨haq, ht⟩ := hQ
        have hcaq : c q = a := (Option.some.inj haq).symm
        obtain ⟨m, hmIcc, hcm, hlabm, hminm⟩ := ht
        obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmIcc
        have hlabm' : ℓ (c ((q + m) % N)) = ℓ (c q) - 1 := by
          rw [hcm]; exact hlabm
        have hq_supp : some (c q) ∈ ω.support := by
          rwa [hcaq]
        have hq_ne := hcorner_not_ends q hq_supp
        have hq_inner : p₁ < q ∧ q < p₂ := by
          by_contra hnot
          have hq_out : q < p₁ ∨ p₂ < q := by omega
          apply hgood
          refine ⟨ka, by omega, hka_supp,
            le_of_lt hka1, le_of_lt hka2, Or.inr (Or.inr ?_)⟩
          exact ⟨q, le_of_lt hqN, hq_out, by rw [hcaq, hcka]⟩
        have hp₂qm : p₂ < q + m := by
          by_contra hle
          have hle' : q + m ≤ p₂ := le_of_not_gt hle
          rcases lt_or_eq_of_le hle' with hltp₂ | heqp₂
          · have hltN : q + m < N := by omega
            apply hdsndS
            refine ⟨(q + m) % N, ?_, ?_, congrArg some hcm⟩
            · rw [Nat.mod_eq_of_lt hltN]; omega
            · rw [Nat.mod_eq_of_lt hltN]; omega
          · have hb_cp2 : b = c p₂ := by
              rw [← hcm]
              by_cases hltN : q + m < N
              · rw [Nat.mod_eq_of_lt hltN, heqp₂]
              · have hp₂N : p₂ = N := by omega
                have hmod : (q + m) % N = 0 := by
                  have : q + m = N := by omega
                  rw [this, Nat.mod_self]
                rw [hmod, hp₂N]
                exact h.last.symm
            exact hne_p₂ (by rw [← hb_cp2]; exact hsnd_supp)
        have hres := dist_eq_sub_of_cycle h hG hN hmN hq_inner.2
          (le_of_lt hp₂qm) hlabm' hminm
        have hres' : (G.dist (some (c p₂)) (some (c ((q + m) % N))) : ℤ) =
            ℓ (c p₂) - ℓ (c ((q + m) % N)) := by
          simpa only [contour_mod_eq h hp] using hres
        refine ⟨(q + m) % N, le_of_lt (Nat.mod_lt _ hN), ?_,
          Or.inr (Or.inl hres')⟩
        rw [hcm]; exact hsnd_supp
      · obtain ⟨hbq, ht⟩ := hQ
        have hcbq : c q = b := (Option.some.inj hbq).symm
        obtain ⟨m, hmIcc, hcm, hlabm, hminm⟩ := ht
        obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmIcc
        have hlabm' : ℓ (c ((q + m) % N)) = ℓ (c q) - 1 := by
          rw [hcm]; exact hlabm
        have hq_supp : some (c q) ∈ ω.support := by
          rw [hcbq]; exact hsnd_supp
        have hq_ne := hcorner_not_ends q hq_supp
        have hq_out : q < p₁ ∨ p₂ < q := by
          by_contra hnot
          have hq_in : p₁ < q ∧ q < p₂ := by omega
          apply hdsndS
          exact ⟨q, hq_in.1, hq_in.2, by rw [hcbq]⟩
        have hq'_supp : some (c ((q + m) % N)) ∈ ω.support := by
          rw [hcm]; exact hfst_supp
        have hq'_ne := hcorner_not_ends _ hq'_supp
        have hq'_inner : p₁ < (q + m) % N ∧ (q + m) % N < p₂ := by
          by_contra hnot
          have hq'_out : (q + m) % N < p₁ ∨ p₂ < (q + m) % N := by omega
          apply hgood
          refine ⟨ka, by omega, hka_supp,
            le_of_lt hka1, le_of_lt hka2, Or.inr (Or.inr ?_)⟩
          exact ⟨(q + m) % N, le_of_lt (Nat.mod_lt _ hN), hq'_out,
            by rw [hcm, hcka]⟩
        rcases hq_out with hqlt | hqgt
        · have hp₁qm : p₁ ≤ q + m := by
            have := Nat.mod_le (q + m) N
            omega
          have hres := dist_eq_sub_of_cycle h hG hN hmN hqlt hp₁qm hlabm' hminm
          have hres' : (G.dist (some (c p₁)) (some (c ((q + m) % N))) : ℤ) =
              ℓ (c p₁) - ℓ (c ((q + m) % N)) := by
            simpa only [contour_mod_eq h hp₁N] using hres
          refine ⟨(q + m) % N, le_of_lt (Nat.mod_lt _ hN), ?_, Or.inl hres'⟩
          rw [hcm]; exact hfst_supp
        · have hqm_ge : N ≤ q + m := by
            by_contra hlt
            have hlt' : q + m < N := by omega
            have hmod : (q + m) % N = q + m := Nat.mod_eq_of_lt hlt'
            omega
          have hqm_lt : q + m < 2 * N := by omega
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hqm_ge
          have htN : t < N := by omega
          have hmodt : (q + m) % N = t := by
            rw [ht, Nat.add_mod_left, Nat.mod_eq_of_lt htN]
          have hqm_eq : q + m = N + (q + m) % N := by
            rw [hmodt, ht]
          have hqP : q < N + p₁ := by omega
          have hPm : N + p₁ ≤ q + m := by omega
          have hres := dist_eq_sub_of_cycle h hG hN hmN hqP hPm hlabm' hminm
          have hcP : c ((N + p₁) % N) = c p₁ := by
            have hmodP : (N + p₁) % N = p₁ % N := by
              rw [Nat.add_comm, Nat.add_mod_right]
            rw [hmodP, contour_mod_eq h hp₁N]
          have hres' : (G.dist (some (c p₁)) (some (c ((q + m) % N))) : ℤ) =
              ℓ (c p₁) - ℓ (c ((q + m) % N)) := by
            rwa [hcP] at hres
          refine ⟨(q + m) % N, le_of_lt (Nat.mod_lt _ hN), ?_, Or.inl hres'⟩
          rw [hcm]; exact hfst_supp

/-- The heights, labels and distances of the corners of a tree have the property of separation by
two corners. -/
theorem IncrementTree.isSeparatedTable (T : IncrementTree) :
    IsSeparatedTable (2 * T.numNodes) (fun i => (T.contourHeights 0).getD i 0)
      (fun i => (T.contourLabels 0).getD i 0) T.mapDist := by
  classical
  intro p₁ p₂ i j h₁ h₂ hp hj hj' hex
  by_cases hnum : T.numNodes = 0
  · have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    refine ⟨0, by omega, ?_, ?_⟩
    · rw [hi0, hj0]
      simp [mapDist]
    · right; right
      refine ⟨by omega, by omega, Or.inl ?_⟩
      intro q hq1 hq2
      have hq0 : q = 0 := by omega
      rw [hq0]
  have hn : 0 < T.numNodes := Nat.pos_of_ne_zero hnum
  have hsize : T.plane.size = T.numNodes + 1 := size_plane T
  have hNsize : 2 * (T.plane.size - 1) = 2 * T.numNodes := by omega
  have ht : 1 < T.plane.size := by omega
  have hlc : IsLabelledContour (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel := by
    have h0 := isLabelledContour_cornerVertex T.plane
      (fun u i h => abs_vertexLabel_step T u i h)
    rwa [hNsize] at h0
  have hGcyc : IsCyclicCornerGraph (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel
      (cornerGraph T.plane T.vertexLabel) := by
    have h0 := isCyclicCornerGraph_cornerVertex_iff.mpr
      (isCornerGraph_cornerGraph T.plane T.vertexLabel)
    rwa [hNsize] at h0
  have hconn := connected_cornerGraph T hn
  obtain ⟨ω, hωlen⟩ := hconn.exists_walk_length_eq_dist
    (some (cornerVertex T.plane i)) (some (cornerVertex T.plane j))
  have hno_none : none ∉ ω.support := by
    intro hmem
    obtain ⟨u, huN, hu_lt⟩ := hex
    obtain ⟨w, hw⟩ := exists_min_vertexLabel T
    have hwi : T.vertexLabel w ≤ T.vertexLabel (cornerVertex T.plane u) := hw _
    rw [vertexLabel_cornerVertex T u] at hwi
    have hci : T.vertexLabel (cornerVertex T.plane i) =
        (T.contourLabels 0).getD i 0 := vertexLabel_cornerVertex T i
    have hwlt : T.vertexLabel w + (T.mapDist i j : ℤ) <
        T.vertexLabel (cornerVertex T.plane i) := by
      rw [hci]
      linarith
    have hGcorner : IsCornerGraph T.vertexLabel (cornerGraph T.plane T.vertexLabel) :=
      isCornerGraph_cornerGraph T.plane T.vertexLabel
    have hdist_none : ((cornerGraph T.plane T.vertexLabel).dist
        (some (cornerVertex T.plane i)) none : ℤ) =
        T.vertexLabel (cornerVertex T.plane i) - T.vertexLabel w + 1 :=
      IsCornerGraph.dist_none hGcorner (abs_vertexLabel_step T) ht hw
        (cornerVertex T.plane i)
    have hwalk_le : (cornerGraph T.plane T.vertexLabel).dist
        (some (cornerVertex T.plane i)) none ≤ T.mapDist i j := by
      calc (cornerGraph T.plane T.vertexLabel).dist
            (some (cornerVertex T.plane i)) none
          ≤ (ω.takeUntil none hmem).length := SimpleGraph.dist_le _
        _ ≤ ω.length := SimpleGraph.Walk.length_takeUntil_le_length ω hmem
        _ = T.mapDist i j := hωlen
    have hdist_le : ((cornerGraph T.plane T.vertexLabel).dist
        (some (cornerVertex T.plane i)) none : ℤ) ≤ (T.mapDist i j : ℤ) := by
      exact_mod_cast hwalk_le
    linarith
  have hsep := IsCyclicCornerGraph.exists_mem_support_of_separated hlc hGcyc h₁ h₂ hp hj
    hj' ω hno_none
  obtain ⟨k, hkN, hksupp, hkd⟩ := hsep
  have hsum : T.mapDist i k + T.mapDist k j = T.mapDist i j := by
    let p := ω.takeUntil (some (cornerVertex T.plane k)) hksupp
    let q := ω.dropUntil (some (cornerVertex T.plane k)) hksupp
    have hpq : p.append q = ω := SimpleGraph.Walk.take_spec ω hksupp
    have hlen_sum : p.length + q.length = ω.length := by
      rw [← SimpleGraph.Walk.length_append, hpq]
    have h1 : T.mapDist i k ≤ p.length := SimpleGraph.dist_le p
    have h2 : T.mapDist k j ≤ q.length := SimpleGraph.dist_le q
    have hle : T.mapDist i k + T.mapDist k j ≤ T.mapDist i j := by
      calc T.mapDist i k + T.mapDist k j ≤ p.length + q.length :=
            Nat.add_le_add h1 h2
        _ = ω.length := hlen_sum
        _ = T.mapDist i j := hωlen
    have htri : T.mapDist i j ≤ T.mapDist i k + T.mapDist k j :=
      hconn.dist_triangle
    omega
  refine ⟨k, hkN, hsum, ?_⟩
  rcases hkd with h1 | h2 | h3
  · left
    simpa only [mapDist, vertexLabel_cornerVertex] using h1
  · right; left
    simpa only [mapDist, vertexLabel_cornerVertex] using h2
  · right; right
    rcases h3 with ⟨hp₁k, hkp₂, hcases⟩
    refine ⟨hp₁k, hkp₂, ?_⟩
    rcases hcases with hk1 | hk2 | ⟨k', hk'N, hk'out, hk'eq⟩
    · left
      have hceq := (cornerVertex_eq_iff T hp₁k hkN).mp hk1.symm
      intro q hq1 hq2
      have hle := hceq.2 q hq1 hq2
      dsimp only
      omega
    · right
      have hceq := (cornerVertex_eq_iff T hkp₂ hp).mp hk2
      exact hceq.2
    · rcases hk'out with hk'lt | hk'gt
      · left
        have hceq := (cornerVertex_eq_iff T (by omega : k' ≤ k) hkN).mp hk'eq
        intro q hq1 hq2
        have hle := hceq.2 q (by omega) hq2
        dsimp only
        omega
      · right
        have hceq := (cornerVertex_eq_iff T (by omega : k ≤ k') hk'N).mp hk'eq.symm
        intro q hkq hqp₂
        exact hceq.2 q hkq (by omega)

end BrownianMap

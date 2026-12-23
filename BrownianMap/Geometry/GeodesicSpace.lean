/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Identification.TwoMetrics

/-!
# Geodesics in compact metric spaces

A compact metric space in which every intermediate distance between two given points is attained
is geodesic.
-/

@[expose] public section

open Set

namespace BrownianMap

private lemma exists_partial_isometry
    {M : Type*} [MetricSpace M] (x y : M)
    (h : ∀ x y : M, ∀ r ∈ Icc 0 (dist x y),
      ∃ m, dist x m = r ∧ dist m y = dist x y - r)
    (F : Finset (Icc (0 : ℝ) (dist x y))) :
    ∃ γ : Icc (0 : ℝ) (dist x y) → M,
      (∀ t ∈ F, dist x (γ t) = (t : ℝ)) ∧
      (∀ t ∈ F, dist (γ t) y = dist x y - (t : ℝ)) ∧
      (∀ s ∈ F, ∀ t ∈ F, dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)|) := by
  let L := dist x y
  induction F using Finset.induction_on_max with
  | empty =>
      refine ⟨fun _ => x, ?_, ?_, ?_⟩ <;> simp
  | insert a s ha ih =>
      rcases ih with ⟨γ, hxγ, hyγ, hdistγ⟩
      have hex : ∃ m : M, dist x m = (a : ℝ) ∧ dist m y = L - (a : ℝ) ∧
          ∀ u ∈ s, dist m (γ u) = (a : ℝ) - (u : ℝ) := by
        by_cases hs : s.Nonempty
        · let t := s.max' hs
          have ht : t ∈ s := s.max'_mem hs
          have hta : t < a := ha t ht
          have hxd : dist x (γ t) = (t : ℝ) := hxγ t ht
          have hyd : dist (γ t) y = L - (t : ℝ) := hyγ t ht
          have hr : (a : ℝ) - (t : ℝ) ∈ Icc 0 (dist (γ t) y) := by
            refine ⟨?_, ?_⟩
            · linarith [show (t : ℝ) < (a : ℝ) from hta]
            · rw [hyd]
              have haL : (a : ℝ) ≤ L := a.2.2
              have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
              linarith
          obtain ⟨m, hmt, hmy⟩ := h (γ t) y ((a : ℝ) - (t : ℝ)) hr
          have hmy' : dist m y = L - (a : ℝ) := by
            rw [hmy, hyd]
            ring
          have hmx : dist x m = (a : ℝ) := by
            apply le_antisymm
            · calc
                dist x m ≤ dist x (γ t) + dist (γ t) m := dist_triangle x (γ t) m
                _ = (t : ℝ) + ((a : ℝ) - (t : ℝ)) := by rw [hxd, hmt]
                _ = (a : ℝ) := by ring
            · have htri := dist_triangle x m y
              linarith
          have hnew : ∀ u ∈ s, dist m (γ u) = (a : ℝ) - (u : ℝ) := by
            intro u hu
            have htu : u ≤ t := by simpa only [t] using s.le_max' u hu
            have hyd_u : dist (γ u) y = L - (u : ℝ) := hyγ u hu
            have hdist_tu : dist (γ t) (γ u) = |(t : ℝ) - (u : ℝ)| :=
              hdistγ t ht u hu
            have hdist_tu' : dist (γ t) (γ u) = (t : ℝ) - (u : ℝ) := by
              rw [hdist_tu, abs_of_nonneg (by linarith [show (u : ℝ) ≤ (t : ℝ) from htu])]
            apply le_antisymm
            · calc
                dist m (γ u) ≤ dist m (γ t) + dist (γ t) (γ u) :=
                  dist_triangle m (γ t) (γ u)
                _ = ((a : ℝ) - (t : ℝ)) + ((t : ℝ) - (u : ℝ)) := by
                  rw [dist_comm m (γ t), hmt, hdist_tu']
                _ = (a : ℝ) - (u : ℝ) := by ring
            · have htri : dist (γ u) y ≤ dist (γ u) m + dist m y :=
                dist_triangle (γ u) m y
              have hcomm : dist (γ u) m = dist m (γ u) := dist_comm (γ u) m
              linarith
          exact ⟨m, hmx, hmy', hnew⟩
        · obtain ⟨m, hmx, hmy⟩ := h x y (a : ℝ) a.2
          refine ⟨m, hmx, ?_, ?_⟩
          · simpa only [L] using hmy
          · intro u hu
            exact (hs ⟨u, hu⟩).elim
      obtain ⟨m, hmx, hmy, hnew⟩ := hex
      let γ' : Icc (0 : ℝ) (dist x y) → M := fun u => if u = a then m else γ u
      refine ⟨γ', ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with hueq | hu_s
        · have hγ'u : γ' u = m := by simp [γ', hueq]
          rw [hγ'u, hueq]
          exact hmx
        · have hune : u ≠ a := ne_of_lt (ha u hu_s)
          have hγ'u : γ' u = γ u := by simp [γ', hune]
          rw [hγ'u]
          exact hxγ u hu_s
      · intro u hu
        rcases Finset.mem_insert.mp hu with hueq | hu_s
        · have hγ'u : γ' u = m := by simp [γ', hueq]
          rw [hγ'u, hueq]
          simpa only [L] using hmy
        · have hune : u ≠ a := ne_of_lt (ha u hu_s)
          have hγ'u : γ' u = γ u := by simp [γ', hune]
          rw [hγ'u]
          exact hyγ u hu_s
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with hueq | hu_s
        · rcases Finset.mem_insert.mp hv with hveq | hv_s
          · rw [hueq, hveq]
            simp [γ']
          · have hval : (v : ℝ) < (a : ℝ) := ha v hv_s
            have hγ'u : γ' u = m := by simp [γ', hueq]
            have hγ'v : γ' v = γ v := by
              have hvne : v ≠ a := ne_of_lt (ha v hv_s)
              simp [γ', hvne]
            rw [hγ'u, hγ'v, hueq, hnew v hv_s, abs_of_nonneg (by linarith)]
        · rcases Finset.mem_insert.mp hv with hveq | hv_s
          · have hγ'u : γ' u = γ u := by
              simp [γ', ne_of_lt (ha u hu_s)]
            have hγ'v : γ' v = m := by simp [γ', hveq]
            rw [hγ'u, hγ'v, hveq, dist_comm, hnew u hu_s, abs_sub_comm]
            rw [abs_of_nonneg (by linarith [show (u : ℝ) < (a : ℝ) from ha u hu_s])]
          · have hune : u ≠ a := ne_of_lt (ha u hu_s)
            have hvne : v ≠ a := ne_of_lt (ha v hv_s)
            have hγ'u : γ' u = γ u := by simp [γ', hune]
            have hγ'v : γ' v = γ v := by simp [γ', hvne]
            rw [hγ'u, hγ'v]
            exact hdistγ u hu_s v hv_s

/-- **A compact space in which there are points at all distances between two given points is
geodesic.** -/
theorem hasGeodesics_of_exists_between {M : Type*} [MetricSpace M] [CompactSpace M]
    (h : ∀ x y : M, ∀ r ∈ Icc 0 (dist x y),
      ∃ m, dist x m = r ∧ dist m y = dist x y - r) :
    HasGeodesics M := by
  intro x y
  let L := dist x y
  have hL : 0 ≤ L := dist_nonneg
  let I := Icc (0 : ℝ) L
  let z0 : I := ⟨0, left_mem_Icc.mpr hL⟩
  let zL : I := ⟨L, right_mem_Icc.mpr hL⟩
  let S : ((I × I) ⊕ Bool) → Set (I → M)
    | Sum.inl p => {γ | dist (γ p.1) (γ p.2) = |(p.1 : ℝ) - (p.2 : ℝ)|}
    | Sum.inr b => if b then {γ | γ z0 = x} else {γ | γ zL = y}
  have hclosed : ∀ i : ((I × I) ⊕ Bool), IsClosed (S i) := by
    intro i
    rcases i with p | b
    · exact isClosed_eq
        (Continuous.dist (continuous_apply p.1) (continuous_apply p.2))
        continuous_const
    · cases b with
      | false => exact isClosed_eq (continuous_apply zL) continuous_const
      | true => exact isClosed_eq (continuous_apply z0) continuous_const
  have hfip : ∀ u : Finset ((I × I) ⊕ Bool),
      (⋂ i ∈ u, S i).Nonempty := by
    intro u
    let F : Finset I := {z0, zL} ∪ u.biUnion (fun i =>
      match i with
      | Sum.inl p => ({p.1, p.2} : Finset I)
      | Sum.inr _ => (∅ : Finset I))
    obtain ⟨γ, hxγ, hyγ, hdistγ⟩ := exists_partial_isometry x y h F
    refine ⟨γ, ?_⟩
    rw [Set.mem_iInter]
    intro i
    rw [Set.mem_iInter]
    intro hi
    rcases i with p | b
    · have hp1 : p.1 ∈ F := by
        rw [Finset.mem_union]
        right
        rw [Finset.mem_biUnion]
        exact ⟨Sum.inl p, hi, by simp⟩
      have hp2 : p.2 ∈ F := by
        rw [Finset.mem_union]
        right
        rw [Finset.mem_biUnion]
        exact ⟨Sum.inl p, hi, by simp⟩
      exact hdistγ p.1 hp1 p.2 hp2
    · cases b with
      | false =>
          have hzL : zL ∈ F := by
            rw [Finset.mem_union]
            exact Or.inl (by simp)
          have hd : dist (γ zL) y = 0 := by
            have := hyγ zL hzL
            simpa only [zL, L, sub_self] using this
          simpa [S] using dist_eq_zero.mp hd
      | true =>
          have hz0 : z0 ∈ F := by
            rw [Finset.mem_union]
            exact Or.inl (by simp)
          have hd : dist x (γ z0) = 0 := by
            have := hxγ z0 hz0
            simpa only [z0] using this
          simpa [S] using (dist_eq_zero.mp hd).symm
  obtain ⟨γ0, hγ0⟩ := CompactSpace.iInter_nonempty hclosed hfip
  have hγ0' : ∀ i, γ0 ∈ S i := by
    simpa only [Set.mem_iInter] using hγ0
  have h0 : γ0 z0 = x := by
    simpa [S] using hγ0' (Sum.inr true)
  have hL0 : γ0 zL = y := by
    simpa [S] using hγ0' (Sum.inr false)
  have hpair : ∀ p q : I, dist (γ0 p) (γ0 q) = |(p : ℝ) - (q : ℝ)| := by
    intro p q
    simpa [S] using hγ0' (Sum.inl (p, q))
  let γ : ℝ → M := fun t => γ0 (Set.projIcc 0 L hL t)
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro s hs t ht
    simp only [γ]
    rw [Set.projIcc_of_mem hL hs, Set.projIcc_of_mem hL ht]
    exact hpair ⟨s, hs⟩ ⟨t, ht⟩
  · simp only [γ]
    rw [Set.projIcc_left hL]
    exact h0
  · simp only [γ]
    rw [Set.projIcc_right hL]
    exact hL0

end BrownianMap

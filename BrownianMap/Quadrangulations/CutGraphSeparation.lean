/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CutGraph
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# A position of least label separates the cut graph

In the cut graph of a labelled contour, no edge between vertices of the contour goes over a position
`k` of least label. So a walk from one side of `k` to the other side meets a vertex which is visited
on both sides of `k`, or the first vertex of the right boundary whose label is less than all labels
of the contour. For the contour of a tree, the vertices visited on both sides of `k` are the
ancestors of the vertex visited at `k`.
-/

@[expose] public section

namespace BrownianMap

variable {V : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}

/-- **A position of least label separates the cut graph.** A walk from a vertex visited before the
position `k` to a vertex visited after `k` meets a vertex visited both before and after `k`, or the
first vertex of the right boundary whose label is less than all labels of the contour. -/
theorem exists_mem_support_of_forall_le {k : ℕ} (hk : k ≤ N) (hmin : ∀ v, ℓ (c k) ≤ ℓ v)
    {x y : V ⊕ ℕ} (ω : (cutGraph c N ℓ).Walk x y) (hx : ∃ p ≤ k, cutVertex c N p = x)
    (hy : ∃ q, k ≤ q ∧ cutVertex c N q = y) :
    (∃ p q, p ≤ k ∧ k ≤ q ∧ cutVertex c N p = cutVertex c N q ∧ cutVertex c N p ∈ ω.support) ∨
      ∃ r, cutLabel c ℓ (.inr r) = ℓ (c k) - 1 ∧ .inr r ∈ ω.support := by
  induction ω with
  | nil =>
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqx⟩ := hy
    exact .inl ⟨p, q, hp, hq, hpx.trans hqx.symm, by simp [hpx]⟩
  | @cons x x' y hadj ω ih =>
    obtain ⟨p, hp, hpx⟩ := hx
    by_cases hx₂ : ∃ q, k ≤ q ∧ cutVertex c N q = x
    · obtain ⟨q, hq, hqx⟩ := hx₂
      exact .inl ⟨p, q, hp, hq, hpx.trans hqx.symm, by simp [hpx]⟩
    by_cases hx' : ∃ p ≤ k, cutVertex c N p = x'
    · rcases ih hx' hy with ⟨p, q, h₁, h₂, h₃, h₄⟩ | ⟨r, h₁, h₂⟩
      · exact .inl ⟨p, q, h₁, h₂, h₃, List.mem_cons_of_mem _ h₄⟩
      · exact .inr ⟨r, h₁, List.mem_cons_of_mem _ h₂⟩
    push Not at hx₂ hx'
    obtain ⟨i, j, harc, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ := hadj
    · have hik : i < k := not_le.1 fun h => hx₂ i h hi
      have hkj : k < j := not_le.1 fun h => hx' j h hj
      have h₁ := harc.2.2 k hik.le hkj
      have h₂ := harc.2.1
      rw [cutLabelAt_of_le c N ℓ (hik.le.trans hk)] at h₁ h₂
      rw [cutLabelAt_of_le c N ℓ hk] at h₁
      have h₃ := hmin (c i)
      have hjN : N < j := by
        by_contra h
        rw [cutLabelAt_of_le c N ℓ (not_lt.1 h)] at h₂
        have := hmin (c j)
        omega
      have hx'r : x' = .inr (j - N - 1) := by rw [← hj, cutVertex, ite_eq_right (by omega)]
      refine .inr ⟨j - N - 1, ?_, ?_⟩
      · rw [← hx'r, ← hj]
        change cutLabelAt c N ℓ j = _
        omega
      · rw [← hx'r]
        exact List.mem_cons_of_mem _ ω.start_mem_support
    · have hjk : j < k := not_le.1 fun h => hx₂ j h hj
      have hki : k < i := not_le.1 fun h => hx' i h hi
      have := harc.1
      omega

end BrownianMap

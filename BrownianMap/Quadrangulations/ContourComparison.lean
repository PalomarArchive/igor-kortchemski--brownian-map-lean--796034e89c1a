/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CutGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Two labelled contours with the same visits

The distances between the corners of a labelled contour, in the graph drawn from these corners,
depend only on which corners are visits of the same vertex and on the differences of the labels.
-/

@[expose] public section

namespace BrownianMap

variable {V V' : Type*} {c : ℕ → V} {c' : ℕ → V'} {N : ℕ} {ℓ : V → ℤ} {ℓ' : V' → ℤ}

private lemma isCyclicTarget_transfer (h' : IsLabelledContour c' N ℓ')
    {f : V → V'} (hf : ∀ i ≤ N, f (c i) = c' i) {k : ℤ} (hℓ : ∀ i ≤ N, ℓ' (c' i) = ℓ (c i) + k)
    {i : ℕ} (hi : i < N) {x : Option V} (hx : IsCyclicTarget c N ℓ i x) :
    IsCyclicTarget c' N ℓ' i (x.map f) := by
  have hmod (q : ℕ) : q % N ≤ N := (Nat.mod_lt q (by omega)).le
  cases x with
  | none =>
    intro v'
    obtain ⟨q, hq, rfl⟩ := h'.exists_eq v'
    rw [hℓ i hi.le, hℓ q hq]
    exact add_le_add_left (hx (c q)) k
  | some v =>
    obtain ⟨m, hm, rfl, hv, hle⟩ := hx
    refine ⟨m, hm, (hf _ (hmod _)).symm, ?_, fun q hq => ?_⟩
    · rw [hf _ (hmod _), hℓ _ (hmod _), hℓ i hi.le, hv]
      omega
    · rw [hℓ i hi.le, hℓ _ (hmod _)]
      exact add_le_add_left (hle q hq) k

private lemma exists_walk_transfer (h' : IsLabelledContour c' N ℓ')
    {G : SimpleGraph (Option V)} {G' : SimpleGraph (Option V')} (hG : IsCyclicCornerGraph c N ℓ G)
    (hG' : IsCyclicCornerGraph c' N ℓ' G') {f : V → V'} (hf : ∀ i ≤ N, f (c i) = c' i) {k : ℤ}
    (hℓ : ∀ i ≤ N, ℓ' (c' i) = ℓ (c i) + k) {x y : Option V} (p : G.Walk x y) :
    ∃ q : G'.Walk (x.map f) (y.map f), q.length = p.length := by
  have hadj {a b : Option V} (hab : G.Adj a b) : G'.Adj (a.map f) (b.map f) := by
    obtain ⟨i, hi, hab⟩ := (hG a b).1 hab
    refine (hG' _ _).2 ⟨i, hi, ?_⟩
    rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact .inl ⟨by simp [hf i hi.le], isCyclicTarget_transfer h' hf hℓ hi hb⟩
    · exact .inr ⟨by simp [hf i hi.le], isCyclicTarget_transfer h' hf hℓ hi ha⟩
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons hab _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.cons (hadj hab) q, by simp [hq]⟩

private lemma dist_le_transfer (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ')
    {G : SimpleGraph (Option V)} {G' : SimpleGraph (Option V')} (hG : IsCyclicCornerGraph c N ℓ G)
    (hG' : IsCyclicCornerGraph c' N ℓ' G')
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c i = c j → c' i = c' j) {k : ℤ}
    (hℓ : ∀ i ≤ N, ℓ' (c' i) = ℓ (c i) + k) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hr : G.Reachable (some (c i)) (some (c j))) :
    G'.Reachable (some (c' i)) (some (c' j)) ∧
      G'.dist (some (c' i)) (some (c' j)) ≤ G.dist (some (c i)) (some (c j)) := by
  choose g hg hgc using h.exists_eq
  have hf (q : ℕ) (hq : q ≤ N) : c' (g (c q)) = c' q := hcc _ (hg _) _ hq (hgc _)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hq : ∃ q : G'.Walk (some (c' i)) (some (c' j)), q.length = p.length := by
    have := exists_walk_transfer h' hG hG' (f := fun v => c' (g v)) hf hℓ p
    simp only [Option.map_some] at this
    rwa [hf i hi, hf j hj] at this
  obtain ⟨q, hq⟩ := hq
  exact ⟨⟨q⟩, by rw [← hp, ← hq]; exact SimpleGraph.dist_le q⟩

/-- **The distances depend only on the visits and on the labels.** If two labelled contours visit
their vertices at the same positions, with labels that differ by a constant, then the graphs drawn
from their corners have the same distances between the vertices of the corners. -/
theorem IsCyclicCornerGraph.dist_eq_dist (h : IsLabelledContour c N ℓ)
    (h' : IsLabelledContour c' N ℓ') {G : SimpleGraph (Option V)} {G' : SimpleGraph (Option V')}
    (hG : IsCyclicCornerGraph c N ℓ G) (hG' : IsCyclicCornerGraph c' N ℓ' G')
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c i = c j ↔ c' i = c' j) {k : ℤ}
    (hℓ : ∀ i ≤ N, ℓ' (c' i) = ℓ (c i) + k) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    G'.dist (some (c' i)) (some (c' j)) = G.dist (some (c i)) (some (c j)) := by
  have key := dist_le_transfer h h' hG hG' (fun i hi j hj => (hcc i hi j hj).1) hℓ hi hj
  have key' := dist_le_transfer h' h hG' hG (fun i hi j hj => (hcc i hi j hj).2) (k := -k)
    (fun q hq => by rw [hℓ q hq]; omega) hi hj
  by_cases hr : G.Reachable (some (c i)) (some (c j))
  · exact le_antisymm (key hr).2 (key' (key hr).1).2
  · have hr' : ¬ G'.Reachable (some (c' i)) (some (c' j)) := fun hr' => hr (key' hr').1
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr,
      SimpleGraph.dist_eq_zero_of_not_reachable hr']

end BrownianMap

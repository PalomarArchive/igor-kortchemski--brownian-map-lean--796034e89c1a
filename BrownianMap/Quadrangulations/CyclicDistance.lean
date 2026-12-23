/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CutGraphDistance
public import BrownianMap.Quadrangulations.LateralCrossing
import all BrownianMap.Quadrangulations.BlockRemoval
import all BrownianMap.Quadrangulations.LateralCrossing

/-!
# Distances in the graph drawn from the corners of a labelled contour

We collect the elementary facts on the graph drawn from the corners in cyclic order: it is
connected, the labels are `1`-Lipschitz, the distance between two corners is bounded by means of the
labels between them, and each edge joins a corner to a later corner, possibly after the end of the
contour. -/

@[expose] public section

namespace BrownianMap

variable {V : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ} {G : SimpleGraph (Option V)}

namespace IsCyclicCornerGraph

/-- The graph drawn from the corners is connected. -/
theorem connected_of_pos (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    (hG : IsCyclicCornerGraph c N ℓ G) : G.Connected :=
  IsCyclicCornerGraph.connected h hN hG

/-- The labels are `1`-Lipschitz for the distance. -/
theorem abs_sub_le_dist (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    (hG : IsCyclicCornerGraph c N ℓ G) (u v : V) :
    |ℓ u - ℓ v| ≤ G.dist (some u) (some v) :=
  reachable_abs_le h hG ((connected_of_pos h hN hG).preconnected _ _)

/-- The distance between two corners is bounded by means of the labels between them. -/
theorem dist_le_add_sub (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    (hG : IsCyclicCornerGraph c N ℓ G) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ N) {a : ℤ}
    (ha : ∀ k, p ≤ k → k ≤ q → a ≤ ℓ (c k)) :
    (G.dist (some (c p)) (some (c q)) : ℤ) ≤ ℓ (c p) + ℓ (c q) - 2 * a + 2 := by
  have h₁ := h.dist_cutVertex_le (m := a) hpq fun k hpk hkq => by
    rw [cutLabelAt_of_le c N ℓ (hkq.trans hq)]
    exact ha k hpk hkq
  have h₂ := h.dist_cutProj_le hN hG (cutVertex c N p) (cutVertex c N q)
  rw [cutLabelAt_of_le c N ℓ (hpq.trans hq), cutLabelAt_of_le c N ℓ hq] at h₁
  rw [cutVertex_of_le c N (hpq.trans hq), cutVertex_of_le c N hq] at h₁ h₂
  have h₃ : G.dist (some (c p)) (some (c q)) ≤
      (cutGraph c N ℓ).dist (.inl (c p)) (.inl (c q)) := h₂
  omega

/-- The distance to the extra vertex. -/
theorem dist_none (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    (hG : IsCyclicCornerGraph c N ℓ G) {m : ℕ} (hmin : ∀ v, ℓ (c m) ≤ ℓ v) (v : V) :
    (G.dist none (some v) : ℤ) = ℓ v - ℓ (c m) + 1 := by
  have hconn := connected_of_pos h hN hG
  have hleast : minLabel c N ℓ = ℓ (c m) := by
    obtain ⟨q, _, hq⟩ := minLabel_mem c N ℓ
    exact le_antisymm (minLabel_le h _) (hq ▸ hmin _)
  have hlow := reachable_abs_le h hG (hconn.preconnected none (some v))
  simp only [extLabel, hleast] at hlow
  have hlow' := (neg_le_abs _).trans hlow
  obtain ⟨p, hp, rfl⟩ := h.exists_eq v
  -- read the contour from the corner `p`
  have hr := h.rotate hN p
  have hGr := (isCyclicCornerGraph_rotate_iff h hN p).2 hG
  have hex : ∃ d, d ≤ N ∧ ℓ (c ((p + d) % N)) = ℓ (c m) := by
    obtain ⟨d, hd, hdm⟩ := hr.exists_eq (c m)
    exact ⟨d, hd, congrArg ℓ hdm⟩
  classical
  obtain ⟨hdN, hd⟩ := Nat.find_spec hex
  have hlt : ∀ k, 0 ≤ k → k < Nat.find hex →
      ℓ (c ((p + Nat.find hex) % N)) < ℓ (c ((p + k) % N)) := by
    intro k _ hk
    rw [hd]
    exact lt_of_le_of_ne (hmin _) fun heq => Nat.find_min hex hk ⟨hk.le.trans hdN, heq.symm⟩
  have hdist := IsCyclicCornerGraph.dist_eq_sub hr hGr (Nat.zero_le _) hdN hlt
  have hp0 : c ((p + 0) % N) = c p := by
    rw [add_zero]
    exact c_mod h hp
  rw [hp0, hd] at hdist
  have hadj : G.Adj none (some (c ((p + Nat.find hex) % N))) :=
    (hG _ _).2 ⟨(p + Nat.find hex) % N, Nat.mod_lt _ hN, .inr ⟨rfl, fun w => by
      rw [hd]
      exact hmin w⟩⟩
  have htri := hconn.dist_triangle (u := none) (v := some (c ((p + Nat.find hex) % N)))
    (w := some (c p))
  rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj, SimpleGraph.dist_comm (u := some _)] at htri
  omega

/-- **The edges drawn from the corners.** The edge drawn from a corner `p` goes to the first later
corner `q` whose label is one less, or, if there is none before the end of the contour, to the first
corner with this label. -/
theorem exists_of_isCyclicTarget (h : IsLabelledContour c N ℓ) {p : ℕ} (hp : p ≤ N) {v : V}
    (ht : IsCyclicTarget c N ℓ p (some v)) :
    ℓ v = ℓ (c p) - 1 ∧
      ((∃ q, p < q ∧ q ≤ N ∧ c q = v ∧ ∀ k, p ≤ k → k < q → ℓ (c p) ≤ ℓ (c k)) ∨
        ∃ q ≤ p, c q = v ∧ (∀ k, p ≤ k → k ≤ N → ℓ (c p) ≤ ℓ (c k)) ∧
          ∀ k < q, ℓ (c p) ≤ ℓ (c k)) := by
  obtain ⟨m, hm, hv, hlab, hle⟩ := ht
  rw [Finset.mem_Icc] at hm
  refine ⟨hlab, ?_⟩
  by_cases hpm : p + m ≤ N
  · refine .inl ⟨p + m, by omega, hpm, by rw [← hv, c_mod h hpm], fun k hpk hk => ?_⟩
    have := hle (k - p) (by omega)
    rwa [Nat.add_sub_cancel' hpk, c_mod h (by omega)] at this
  · refine .inr ⟨p + m - N, by omega, ?_, fun k hpk hk => ?_, fun k hk => ?_⟩
    · rw [← hv, Nat.mod_eq_sub_mod (by omega), c_mod h (by omega)]
    · have := hle (k - p) (by omega)
      rwa [Nat.add_sub_cancel' hpk, c_mod h hk] at this
    · have := hle (k + N - p) (by omega)
      rwa [show p + (k + N - p) = k + N by omega, Nat.add_mod_right, c_mod h (by omega)] at this

end IsCyclicCornerGraph

end BrownianMap

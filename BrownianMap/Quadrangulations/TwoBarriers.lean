/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Barrier
public import BrownianMap.Quadrangulations.CyclicDistance
public import BrownianMap.Quadrangulations.LateralCrossing
public import BrownianMap.Quadrangulations.LeftBarrier
public import BrownianMap.Quadrangulations.RightBarrier

/-!
# Two barriers

If a labelled contour has a right barrier and a left barrier at the same label `y`, and `z` is a
vertex visited outside the part of the contour of each barrier, then, up to `δ`, the distance from
`z` to the points of the simple geodesic from the root to a vertex of least label decreases at full
speed from the point of label `y` towards at least one side.
-/

@[expose] public section

namespace BrownianMap

variable {V : Type*} {c : ℕ → V} {N m : ℕ} {ℓ : V → ℤ} {G : SimpleGraph (Option V)}
  {y : ℤ} {ε δ : ℕ}

private lemma c_mod_le (h : IsLabelledContour c N ℓ) {q : ℕ} (hq : q ≤ N) :
    c (q % N) = c q := by
  rcases lt_or_eq_of_le hq with hlt | hEq
  · rw [Nat.mod_eq_of_lt hlt]
  · subst hEq
    rw [Nat.mod_self]
    exact h.last.symm

private lemma dist_getVert_eq_of_geodesic {α : Type*} {H : SimpleGraph α} {a b : α}
    (hconn : H.Connected) (w : H.Walk a b) (hlen : w.length = H.dist a b)
    {i : ℕ} (hi : i ≤ w.length) :
    H.dist (w.getVert i) b = w.length - i ∧ H.dist a (w.getVert i) = i := by
  have htake : H.dist a (w.getVert i) ≤ i := by
    have h := SimpleGraph.dist_le (w.take i)
    rwa [SimpleGraph.Walk.take_length, Nat.min_eq_left hi] at h
  have hdrop : H.dist (w.getVert i) b ≤ w.length - i := by
    have h := SimpleGraph.dist_le (w.drop i)
    rwa [SimpleGraph.Walk.drop_length] at h
  have htri := hconn.dist_triangle (u := a) (v := w.getVert i) (w := b)
  have hsum : H.dist a (w.getVert i) + H.dist (w.getVert i) b = w.length := by
    apply le_antisymm
    · calc H.dist a (w.getVert i) + H.dist (w.getVert i) b
          ≤ i + (w.length - i) := Nat.add_le_add htake hdrop
        _ = w.length := Nat.add_sub_of_le hi
    · rw [hlen]
      exact htri
  constructor <;> omega

private lemma dist_getVert_pair_of_geodesic {α : Type*} {H : SimpleGraph α} {a b : α}
    (hconn : H.Connected) (w : H.Walk a b) (hlen : w.length = H.dist a b)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    H.dist (w.getVert i) (w.getVert j) = j - i := by
  have hi : i ≤ w.length := le_trans hij hj
  have h1 := (dist_getVert_eq_of_geodesic hconn w hlen hj).2
  have h2 := (dist_getVert_eq_of_geodesic hconn w hlen hi).2
  have htake : H.dist (w.getVert i) (w.getVert j) ≤ j - i := by
    let p := (w.drop i).take (j - i)
    have hp_len : p.length = j - i := by
      simp only [p, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
      omega
    have hd := SimpleGraph.dist_le p
    rw [hp_len] at hd
    simpa [p, SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hij] using hd
  have htri := hconn.dist_triangle (u := a) (v := w.getVert i) (w := w.getVert j)
  omega

private lemma exists_last_le {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : ∃ k, k ≤ n ∧ P k) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ k, i < k → k ≤ n → ¬ P k := by
  classical
  let i := Nat.findGreatest P n
  have hspec := (Nat.findGreatest_eq_iff (P := P) (k := n) (m := i)).1 rfl
  have hile : i ≤ n := hspec.1
  have hPi : P i := by
    by_cases hi0 : i = 0
    · rcases h with ⟨k, hkn, hPk⟩
      by_cases hk0 : k = 0
      · simpa [hi0, ← hk0] using hPk
      · exfalso
        have hlt : Nat.findGreatest P n < k := by omega
        exact hspec.2.2 hlt hkn hPk
    · exact hspec.2.1 hi0
  refine ⟨i, hile, hPi, ?_⟩
  intro k hik hkn
  exact hspec.2.2 hik hkn

private lemma first_position_lt (h : IsLabelledContour c N ℓ) (hN : 0 < N) {p : ℕ}
    (hp : ∀ p' < p, ℓ (c p) < ℓ (c p')) : p < N := by
  by_contra hnot
  have hNp : N ≤ p := le_of_not_gt hnot
  rcases lt_or_eq_of_le hNp with hlt | heq
  · obtain ⟨q, hqN, hcq⟩ := h.exists_eq (c p)
    have hqp : q < p := lt_of_le_of_lt hqN hlt
    have := hp q hqp
    rw [hcq] at this
    exact lt_irrefl _ this
  · have h0p : 0 < p := by omega
    have := hp 0 h0p
    rw [← heq, h.last] at this
    exact lt_irrefl _ this

/-- **Two barriers.** Suppose that there are a right barrier and a left barrier at the label `y`,
for the distance `ε`. Let `z` be a vertex that has a visit outside the part of the contour of each
of them. Then, up to `δ`, the distance from `z` to the points of the simple geodesic from the root
to the least label decreases at full speed from its point of label `y` towards at least one side. -/
theorem IsLabelledContour.dist_add_le_or_of_isBarrier (h : IsLabelledContour c N ℓ)
    (hN : 0 < N) (hG : IsCyclicCornerGraph c N ℓ G) (hm : m ≤ N)
    (hmin : ∀ v, ℓ (c m) ≤ ℓ v)
    {s₀ s s₁ s₀' s' : ℕ} {b b' : BarrierData}
    (hs₀ : IsFirstPosition (fun p => ℓ (c p)) (y + ε) s₀)
    (hs : IsFirstPosition (fun p => ℓ (c p)) y s)
    (hs₁ : IsFirstPosition (fun p => ℓ (c p)) (y - ε) s₁)
    (hs₀' : IsLastPosition (fun p => ℓ (c p)) N (y + ε) s₀')
    (hs' : IsLastPosition (fun p => ℓ (c p)) N y s')
    (hb : IsRightBarrier c ℓ y ε δ s₀ s m b)
    (hb' : IsLeftBarrier c N ℓ y ε δ s₀' s' m b')
    {z : V} (hz : ∃ p ≤ N, c p = z ∧ ¬ (b.left < p ∧ p < b.right))
    (hz' : ∃ p ≤ N, c p = z ∧ ¬ (b'.left < p ∧ p < b'.right)) :
    G.dist (some z) (some (c s₀)) + ε ≤ G.dist (some z) (some (c s)) ∨
      G.dist (some z) (some (c s₁)) + ε ≤ G.dist (some z) (some (c s)) + δ := by
  classical
  by_cases hε : ε = 0
  · subst hε
    left
    have hs_lab : ℓ (c s) = y := hs.1
    have hs₀_lab : ℓ (c s₀) = y := by
      have h := hs₀.1
      change ℓ (c s₀) = y + (0 : ℤ) at h
      simpa using h
    have hs_gt : ∀ p < s, y < ℓ (c p) := fun p hp => hs.2 p hp
    have hs₀_gt : ∀ p < s₀, y < ℓ (c p) := by
      intro p hp
      have h := hs₀.2 p hp
      change y + (0 : ℤ) < ℓ (c p) at h
      simpa using h
    have hs₀eq : s₀ = s := by
      have hle1 : s₀ ≤ s := by
        by_contra hnot
        have hlt : s < s₀ := lt_of_not_ge hnot
        have h1 := hs₀_gt s hlt
        rw [hs_lab] at h1
        omega
      have hle2 : s ≤ s₀ := by
        by_contra hnot
        have hlt : s₀ < s := lt_of_not_ge hnot
        have h1 := hs_gt s₀ hlt
        rw [hs₀_lab] at h1
        omega
      exact le_antisymm hle1 hle2
    rw [hs₀eq]
    simp
  · have hεpos : 0 < ε := Nat.pos_of_ne_zero hε
    have hs₀_lab : ℓ (c s₀) = y + (ε : ℤ) := hs₀.1
    have hs_lab : ℓ (c s) = y := hs.1
    have hs₁_lab : ℓ (c s₁) = y - (ε : ℤ) := hs₁.1
    have hs₀'_lab : ℓ (c s₀') = y + (ε : ℤ) := hs₀'.2.1
    have hs_gt : ∀ p < s, y < ℓ (c p) := fun p hp => hs.2 p hp
    have hs₀_gt : ∀ p < s₀, y + (ε : ℤ) < ℓ (c p) := fun p hp => hs₀.2 p hp
    have hs₁_gt : ∀ p < s₁, y - (ε : ℤ) < ℓ (c p) := fun p hp => hs₁.2 p hp
    have hs₀'_gt : ∀ p, s₀' < p → p ≤ N → y + (ε : ℤ) < ℓ (c p) :=
      fun p hp hpN => hs₀'.2.2 p hp hpN
    have hs₀_lt_s : s₀ < s := by
      have hnot : ¬ s < s₀ := by
        intro hlt
        have h1 := hs₀_gt s hlt
        rw [hs_lab] at h1
        omega
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with hlt | heq
      · exact hlt
      · exfalso
        have h1 := hs₀_lab
        rw [heq, hs_lab] at h1
        omega
    have hs₀_le_m : s₀ ≤ m := by
      by_contra hnot
      have hlt : m < s₀ := lt_of_not_ge hnot
      have h1 := hs₀_gt m hlt
      have h2 := hmin (c s₀)
      rw [hs₀_lab] at h2
      omega
    have hs₁_le_m : s₁ ≤ m := by
      by_contra hnot
      have hlt : m < s₁ := lt_of_not_ge hnot
      have h1 := hs₁_gt m hlt
      have h2 := hmin (c s₁)
      rw [hs₁_lab] at h2
      omega
    have hs_le_N : s ≤ N := by
      have h1 : s ≤ b.start := hb.toIsRightBarrierShape.le_start
      have h2 : b.start + b.length < b.right := hb.toIsRightBarrierShape.start_add_lt
      have h3 : b.right ≤ m := hb.toIsRightBarrierShape.right_le
      omega
    have hs₀_le_N : s₀ ≤ N := le_trans hs₀_le_m hm
    have hs₁_le_N : s₁ ≤ N := le_trans hs₁_le_m hm
    have hs₀_le_s₀' : s₀ ≤ s₀' := by
      by_contra hnot
      have hlt : s₀' < s₀ := lt_of_not_ge hnot
      have h1 := hs₀'_gt s₀ hlt hs₀_le_N
      rw [hs₀_lab] at h1
      omega
    have hs_le_s₀' : s ≤ s₀' := by
      by_contra hnot
      have hlt : s₀' < s := lt_of_not_ge hnot
      have h1 := hs₀'_gt s hlt hs_le_N
      rw [hs_lab] at h1
      omega
    by_contra hnot
    have hA : G.dist (some z) (some (c s)) < G.dist (some z) (some (c s₀)) + ε :=
      not_le.mp fun h => hnot (Or.inl h)
    have hB : G.dist (some z) (some (c s)) + δ <
        G.dist (some z) (some (c s₁)) + ε :=
      not_le.mp fun h => hnot (Or.inr h)
    have hA_z : (G.dist (some z) (some (c s)) : ℤ) <
        (G.dist (some z) (some (c s₀)) : ℤ) + (ε : ℤ) := by
      exact_mod_cast hA
    have hB_z : (G.dist (some z) (some (c s)) : ℤ) + (δ : ℤ) <
        (G.dist (some z) (some (c s₁)) : ℤ) + (ε : ℤ) := by
      exact_mod_cast hB
    have hconn : G.Connected := IsCyclicCornerGraph.connected_of_pos h hN hG
    obtain ⟨W, hWlen⟩ := (hconn (some z) (some (c s))).exists_walk_length_eq_dist
    let n := W.length
    have hn : n = G.dist (some z) (some (c s)) := hWlen
    have hnoneW : none ∉ W.support := by
      intro hmem
      obtain ⟨i, hget, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
      have hg := dist_getVert_eq_of_geodesic hconn W hWlen hi
      rw [hget] at hg
      have hdn_s := IsCyclicCornerGraph.dist_none h hN hG hmin (c s)
      have hdn_s₁ := IsCyclicCornerGraph.dist_none h hN hG hmin (c s₁)
      have hdiff_none : (G.dist none (some (c s)) : ℤ) =
          (G.dist none (some (c s₁)) : ℤ) + (ε : ℤ) := by
        rw [hdn_s, hdn_s₁, hs_lab, hs₁_lab]
        omega
      have hdist_s : (G.dist (some z) (some (c s)) : ℤ) =
          (G.dist (some z) none : ℤ) + (G.dist none (some (c s)) : ℤ) := by
        have h1 : G.dist (some z) none = i := hg.2
        have h2 : G.dist none (some (c s)) = W.length - i := hg.1
        rw [h1, h2, ← hWlen, Nat.cast_sub hi]
        omega
      have htri := hconn.dist_triangle (u := some z) (v := none)
        (w := some (c s₁))
      have htri_z : (G.dist (some z) (some (c s₁)) : ℤ) ≤
          (G.dist (some z) none : ℤ) + (G.dist none (some (c s₁)) : ℤ) := by
        exact_mod_cast htri
      omega
    let gv : ℕ → V := fun i => (W.getVert i).getD z
    have hgv : ∀ i, W.getVert i = some (gv i) := by
      intro i
      have hmem := W.getVert_mem_support i
      cases hget : W.getVert i with
      | none => exact False.elim (hnoneW (hget ▸ hmem))
      | some w => simp [gv, hget]
    have hgv0 : gv 0 = z := by
      have h : some (gv 0) = some z := by
        rw [← hgv 0]
        exact W.getVert_zero
      exact Option.some.inj h
    have hgvn : gv n = c s := by
      have h : some (gv n) = some (c s) := by
        rw [← hgv n]
        have hlen : n = W.length := rfl
        rw [hlen]
        exact W.getVert_length
      exact Option.some.inj h
    have hdist_z_gv : ∀ {i : ℕ}, i ≤ n → G.dist (some z) (some (gv i)) = i := by
      intro i hi
      have h := (dist_getVert_eq_of_geodesic hconn W hWlen hi).2
      rwa [hgv i] at h
    have hdist_gv_s : ∀ {i : ℕ}, i ≤ n →
        G.dist (some (gv i)) (some (c s)) = n - i := by
      intro i hi
      have h := (dist_getVert_eq_of_geodesic hconn W hWlen hi).1
      rwa [hgv i] at h
    have hdist_gv_pair : ∀ {i j : ℕ}, i ≤ j → j ≤ n →
        G.dist (some (gv i)) (some (gv j)) = j - i := by
      intro i j hij hj
      have h := dist_getVert_pair_of_geodesic hconn W hWlen hij hj
      rwa [hgv i, hgv j] at h
    have hgv_inj : ∀ {i j : ℕ}, i ≤ n → j ≤ n → gv i = gv j → i = j := by
      intro i j hi hj hij
      have h1 := hdist_z_gv hi
      have h2 := hdist_z_gv hj
      rw [hij] at h1
      omega
    have hsplit_z : ∀ {i : ℕ}, i ≤ n →
        (G.dist (some z) (some (c s)) : ℤ) =
          (G.dist (some z) (some (gv i)) : ℤ) +
            (G.dist (some (gv i)) (some (c s)) : ℤ) := by
      intro i hi
      have h1 := hdist_z_gv hi
      have h2 := hdist_gv_s hi
      have hsum : G.dist (some z) (some (c s)) = n := hWlen.symm
      rw [h1, h2, hsum, Nat.cast_sub hi]
      ring
    have hvisit : ∀ i, i ≤ n → ∀ p ≤ N, c p = gv i → s₀ < p ∧ p ≤ s₀' := by
      intro i hi p hpN hcp
      by_cases hp_le : p ≤ s₀
      · have hp_le_s : p ≤ s := le_trans hp_le (le_of_lt hs₀_lt_s)
        have hds0 : (G.dist (some (c p)) (some (c s₀)) : ℤ) =
            ℓ (c p) - (y + ε) := by
          have hlt : ∀ k, p ≤ k → k < s₀ → ℓ (c s₀) < ℓ (c k) := by
            intro k _ hk
            rw [hs₀_lab]
            exact hs₀_gt k hk
          have h := IsCyclicCornerGraph.dist_eq_sub h hG hp_le hs₀_le_N hlt
          rwa [hs₀_lab] at h
        have hds : (G.dist (some (c p)) (some (c s)) : ℤ) = ℓ (c p) - y := by
          have hlt : ∀ k, p ≤ k → k < s → ℓ (c s) < ℓ (c k) := by
            intro k _ hk
            rw [hs_lab]
            exact hs_gt k hk
          have h := IsCyclicCornerGraph.dist_eq_sub h hG hp_le_s hs_le_N hlt
          rwa [hs_lab] at h
        have hrel : (G.dist (some (gv i)) (some (c s)) : ℤ) =
            (G.dist (some (gv i)) (some (c s₀)) : ℤ) + (ε : ℤ) := by
          have h1 : G.dist (some (gv i)) (some (c s₀)) =
              G.dist (some (c p)) (some (c s₀)) := by rw [hcp]
          have h2 : G.dist (some (gv i)) (some (c s)) =
              G.dist (some (c p)) (some (c s)) := by rw [hcp]
          rw [h1, h2, hds0, hds]
          ring
        have htri : (G.dist (some z) (some (c s₀)) : ℤ) ≤
            (G.dist (some z) (some (gv i)) : ℤ) +
              (G.dist (some (gv i)) (some (c s₀)) : ℤ) := by
          exact_mod_cast hconn.dist_triangle (u := some z) (v := some (gv i))
            (w := some (c s₀))
        have hsplit := hsplit_z hi
        omega
      · have hp_s₀ : s₀ < p := lt_of_not_ge hp_le
        by_contra hnot2
        have hp_gt : s₀' < p := by
          by_contra hle
          exact hnot2 ⟨hp_s₀, le_of_not_gt hle⟩
        let c' : ℕ → V := fun q => c ((p + q) % N)
        have hr : IsLabelledContour c' N ℓ := h.rotate hN p
        have hGr : IsCyclicCornerGraph c' N ℓ G :=
          (isCyclicCornerGraph_rotate_iff h hN p).2 hG
        have hc'0 : c' 0 = c p := by
          show c ((p + 0) % N) = c p
          rw [add_zero, c_mod_le h hpN]
        have hc's₀ : c' (N - p + s₀) = c s₀ := by
          show c ((p + (N - p + s₀)) % N) = c s₀
          have hsum : p + (N - p + s₀) = s₀ + N := by omega
          rw [hsum, Nat.add_mod_right, c_mod_le h hs₀_le_N]
        have hc's : c' (N - p + s) = c s := by
          show c ((p + (N - p + s)) % N) = c s
          have hsum : p + (N - p + s) = s + N := by omega
          rw [hsum, Nat.add_mod_right, c_mod_le h hs_le_N]
        have hj₀_le_N : N - p + s₀ ≤ N := by omega
        have hj₁_le_N : N - p + s ≤ N := by omega
        have hlt₀ : ∀ k, 0 ≤ k → k < N - p + s₀ →
            ℓ (c' (N - p + s₀)) < ℓ (c' k) := by
          intro k _ hk
          rw [hc's₀]
          by_cases hpk : p + k < N
          · have hc'k : c' k = c (p + k) := by
              show c ((p + k) % N) = c (p + k)
              rw [Nat.mod_eq_of_lt hpk]
            have h := hs₀'_gt (p + k) (by omega) (le_of_lt hpk)
            rw [hc'k, hs₀_lab]
            exact h
          · have hpk_ge : N ≤ p + k := le_of_not_gt hpk
            have hk' : p + k - N < s₀ := by omega
            have hc'k : c' k = c (p + k - N) := by
              show c ((p + k) % N) = c (p + k - N)
              rw [Nat.mod_eq_sub_mod hpk_ge,
                Nat.mod_eq_of_lt (by omega : p + k - N < N)]
            have h := hs₀_gt (p + k - N) hk'
            rw [hc'k, hs₀_lab]
            exact h
        have hlt₁ : ∀ k, 0 ≤ k → k < N - p + s →
            ℓ (c' (N - p + s)) < ℓ (c' k) := by
          intro k _ hk
          rw [hc's]
          by_cases hpk : p + k < N
          · have hc'k : c' k = c (p + k) := by
              show c ((p + k) % N) = c (p + k)
              rw [Nat.mod_eq_of_lt hpk]
            rw [hc'k, hs_lab]
            have h1 := hs₀'_gt (p + k) (by omega) (le_of_lt hpk)
            omega
          · have hpk_ge : N ≤ p + k := le_of_not_gt hpk
            have hk' : p + k - N < s := by omega
            have hc'k : c' k = c (p + k - N) := by
              show c ((p + k) % N) = c (p + k - N)
              rw [Nat.mod_eq_sub_mod hpk_ge,
                Nat.mod_eq_of_lt (by omega : p + k - N < N)]
            rw [hc'k, hs_lab]
            exact hs_gt (p + k - N) hk'
        have hd0 : (G.dist (some (c' 0)) (some (c' (N - p + s₀))) : ℤ) =
            ℓ (c' 0) - ℓ (c' (N - p + s₀)) :=
          IsCyclicCornerGraph.dist_eq_sub hr hGr (Nat.zero_le _) hj₀_le_N hlt₀
        have hd1 : (G.dist (some (c' 0)) (some (c' (N - p + s))) : ℤ) =
            ℓ (c' 0) - ℓ (c' (N - p + s)) :=
          IsCyclicCornerGraph.dist_eq_sub hr hGr (Nat.zero_le _) hj₁_le_N hlt₁
        rw [hc'0, hc's₀, hs₀_lab] at hd0
        rw [hc'0, hc's, hs_lab] at hd1
        have hrel : (G.dist (some (gv i)) (some (c s)) : ℤ) =
            (G.dist (some (gv i)) (some (c s₀)) : ℤ) + (ε : ℤ) := by
          have h1 : G.dist (some (gv i)) (some (c s₀)) =
              G.dist (some (c p)) (some (c s₀)) := by rw [hcp]
          have h2 : G.dist (some (gv i)) (some (c s)) =
              G.dist (some (c p)) (some (c s)) := by rw [hcp]
          rw [h1, h2, hd0, hd1]
          ring
        have htri : (G.dist (some z) (some (c s₀)) : ℤ) ≤
            (G.dist (some z) (some (gv i)) : ℤ) +
              (G.dist (some (gv i)) (some (c s₀)) : ℤ) := by
          exact_mod_cast hconn.dist_triangle (u := some z) (v := some (gv i))
            (w := some (c s₀))
        have hsplit := hsplit_z hi
        omega
    have hfirst_close : ∀ {i j : ℕ} {y' : ℤ}, i ≤ n → j ≤ N → c j = gv i →
        IsFirstPosition (fun p => ℓ (c p)) y' j → |y' - y| < ε := by
      intro i j y' hi hjN hcj hj
      have hvis := hvisit i hi j hjN hcj
      have hj_lab : ℓ (c j) = y' := hj.1
      have hj_gt : ∀ p < j, y' < ℓ (c p) := fun p hp => hj.2 p hp
      by_cases hlt : y' < y + ε
      · by_cases hgt : y - ε < y'
        · exact abs_lt.mpr ⟨by omega, by omega⟩
        · have hle : y' ≤ y - ε := by omega
          have hj_le_s₁ : s₁ ≤ j := by
            by_contra hnot
            have hlt' : j < s₁ := lt_of_not_ge hnot
            have hgt' := hs₁_gt j hlt'
            rw [hj_lab] at hgt'
            omega
          have hsj : s ≤ j := by
            by_contra hnot
            have hlt' : j < s := lt_of_not_ge hnot
            have hgt' := hs_gt j hlt'
            rw [hj_lab] at hgt'
            omega
          have hdsj : (G.dist (some (c s)) (some (c j)) : ℤ) = y - y' := by
            have hlt' : ∀ k, s ≤ k → k < j → ℓ (c j) < ℓ (c k) := by
              intro k _ hk
              rw [hj_lab]
              exact hj_gt k hk
            have h := IsCyclicCornerGraph.dist_eq_sub h hG hsj hjN hlt'
            rw [hs_lab, hj_lab] at h
            exact h
          have hds₁j : (G.dist (some (c s₁)) (some (c j)) : ℤ) = (y - ε) - y' := by
            have hlt' : ∀ k, s₁ ≤ k → k < j → ℓ (c j) < ℓ (c k) := by
              intro k _ hk
              rw [hj_lab]
              exact hj_gt k hk
            have h := IsCyclicCornerGraph.dist_eq_sub h hG hj_le_s₁ hjN hlt'
            rw [hs₁_lab, hj_lab] at h
            exact h
          have hrel : (G.dist (some (c j)) (some (c s)) : ℤ) =
              (G.dist (some (c j)) (some (c s₁)) : ℤ) + (ε : ℤ) := by
            rw [SimpleGraph.dist_comm (u := some (c j)) (v := some (c s)),
              SimpleGraph.dist_comm (u := some (c j)) (v := some (c s₁)), hdsj, hds₁j]
            ring
          have htri : (G.dist (some z) (some (c s₁)) : ℤ) ≤
              (G.dist (some z) (some (c j)) : ℤ) +
                (G.dist (some (c j)) (some (c s₁)) : ℤ) := by
            exact_mod_cast hconn.dist_triangle (u := some z) (v := some (c j))
              (w := some (c s₁))
          have hsplit' : (G.dist (some z) (some (c s)) : ℤ) =
              (G.dist (some z) (some (c j)) : ℤ) +
                (G.dist (some (c j)) (some (c s)) : ℤ) := by
            have h := hsplit_z hi
            rwa [← hcj] at h
          omega
      · have := hj_gt s₀ hvis.1
        rw [hs₀_lab] at this
        omega
    let P : ℕ → Prop := fun i =>
      ∃ j, j ≤ N ∧ c j = gv i ∧ ∀ p' < j, ℓ (c j) < ℓ (c p')
    have hP : ∃ i, i ≤ n ∧ P i := by
      refine ⟨n, le_rfl, s, hs_le_N, ?_, ?_⟩
      · exact hgvn.symm
      · intro p' hp'
        rw [hs_lab]
        exact hs_gt p' hp'
    let i₁ := Nat.find hP
    have hi₁_spec : i₁ ≤ n ∧ P i₁ := Nat.find_spec hP
    have hi₁_le : i₁ ≤ n := hi₁_spec.1
    obtain ⟨j, hjN, hcj_gv, hjfirst⟩ := hi₁_spec.2
    let y' : ℤ := ℓ (c j)
    have hjpos : IsFirstPosition (fun p => ℓ (c p)) y' j := ⟨rfl, hjfirst⟩
    have hy : |y' - y| < ε := hfirst_close hi₁_le hjN hcj_gv hjpos
    have hP_min : ∀ k, k ≤ n → P k → i₁ ≤ k :=
      fun k hk hPk => Nat.find_min' hP ⟨hk, hPk⟩
    let isRight : V → Prop := fun w =>
      ∃ p ≤ N, c p = w ∧ b.left < p ∧ p < b.right
    have right_all_visits : ∀ {i : ℕ}, i ≤ n → isRight (gv i) →
        ∀ p ≤ N, c p = gv i → b.left < p ∧ p < b.right := by
      intro i hi hright p hpN hcp
      by_contra hnot
      obtain ⟨p0, hp0N, hcp0, hp0l, hp0r⟩ := hright
      have hbleN : b.left ≤ N := by
        have := hb.toIsRightBarrierShape.left_lt
        omega
      have hbrN : b.right ≤ N := by
        have := hb.toIsRightBarrierShape.right_le
        omega
      have heq_left : gv i = c b.left := by
        rcases lt_or_ge p b.left with hp1 | hp1
        · have heq := h.eq_of_lt p p0 b.left b.right (by omega) (by omega)
            (by omega) hbrN (hcp.trans hcp0.symm)
            hb.toIsRightBarrierShape.left_eq_right
          exact hcp.symm.trans heq
        · rcases eq_or_lt_of_le hp1 with hp_eq | hp_gt
          · subst hp_eq
            exact hcp.symm
          · rcases lt_or_ge p b.right with hp2 | hp2
            · exact (hnot ⟨hp_gt, hp2⟩).elim
            · rcases eq_or_lt_of_le hp2 with hp_eq2 | hp_gt2
              · subst hp_eq2
                refine hcp.symm.trans ?_
                rw [hb.toIsRightBarrierShape.left_eq_right]
              · have heq := h.eq_of_lt b.left b.right p0 p (by omega) (by omega)
                  (by omega) hpN hb.toIsRightBarrierShape.left_eq_right
                  (hcp0.trans hcp.symm)
                exact hcp0.symm.trans heq.symm
      have hvisit_left := hvisit i hi b.left hbleN heq_left.symm
      have := hb.toIsRightBarrierShape.left_lt
      omega
    have hblock_min : ∃ p₀, b.start ≤ p₀ ∧ p₀ ≤ b.start + b.length ∧
        ℓ (c p₀) = y - (b.drop : ℤ) := by
      have hisDepth : IsDepth (contourSegment c b.start b.length)
          (ℓ ∘ Subtype.val) b.depth := hb.toIsRightBarrierShape.isDepth
      have hlabel_start : ℓ (c b.start) = y - (b.drop : ℤ) + (b.depth : ℤ) :=
        hb.toIsRightBarrierShape.label_start_eq
      obtain ⟨vmin, hvmin⟩ := Set.mem_range.mp hisDepth.1
      obtain ⟨rmin, hrminM, hrminv⟩ := vmin.2
      have hroot_label : ℓ ((contourSegment c b.start b.length 0 :
          {v // ∃ q ≤ b.length, c (b.start + q) = v}) : V) = ℓ (c b.start) := by
        change ℓ (c (b.start + min 0 b.length)) = ℓ (c b.start)
        simp
      have hmin_label : ℓ (c (b.start + rmin)) = y - (b.drop : ℤ) := by
        have hv : ℓ (vmin : V) = y - (b.drop : ℤ) := by
          have h := hvmin
          simp only [Function.comp_apply] at h
          rw [h, hroot_label, hlabel_start]
          omega
        rw [hrminv]
        exact hv
      refine ⟨b.start + rmin, Nat.le_add_right _ _, by omega, hmin_label⟩
    obtain ⟨p₀, hp₀_start, hp₀_end, hp₀_lab⟩ := hblock_min
    have hdrop_ge : (ε : ℤ) ≤ (b.drop : ℤ) := by
      have h := hb.isAdmissible.add_low_le
      have h1 : ε + b.low ≤ b.drop := h
      exact_mod_cast (le_trans (Nat.le_add_right ε b.low) h1)
    have hy_lower : y - (ε : ℤ) < y' := by
      have := (abs_lt.mp hy).1
      omega
    have hp₀_lt_y' : y - (b.drop : ℤ) < y' := by omega
    have hj_lt_p₀ : j < p₀ := by
      by_contra hnot
      have hle : p₀ ≤ j := not_lt.mp hnot
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h := hjfirst p₀ hlt
        change y' < ℓ (c p₀) at h
        rw [hp₀_lab] at h
        omega
      · have h : ℓ (c p₀) = y' := by
          rw [heq]
        rw [hp₀_lab] at h
        omega
    have hstart_add_lt : b.start + b.length < b.right :=
      hb.toIsRightBarrierShape.start_add_lt
    have hvis_j := hvisit i₁ hi₁_le j hjN hcj_gv
    have hcj_right : isRight (c j) := by
      refine ⟨j, hjN, rfl, ?_, ?_⟩
      · have := hb.toIsRightBarrierShape.left_lt
        omega
      · omega
    have hgv_i₁_right : isRight (gv i₁) := by
      rw [← hcj_gv]
      exact hcj_right
    have hz_not_right : ¬ isRight z := by
      intro hr
      obtain ⟨p, hpN, hcp, hnotin⟩ := hz
      have hrz : isRight (gv 0) := by rw [hgv0]; exact hr
      have hmem := right_all_visits (Nat.zero_le n) hrz p hpN (by rw [hcp, hgv0])
      exact hnotin hmem
    obtain ⟨i₂, hi₂_le_i₁, hi₂_not_right, hi₂_max⟩ :=
      exists_last_le (P := fun i => ¬ isRight (gv i)) (n := i₁)
        ⟨0, Nat.zero_le _, by rw [hgv0]; exact hz_not_right⟩
    have hi₂_le_n : i₂ ≤ n := le_trans hi₂_le_i₁ hi₁_le
    have hi₂_lt_i₁ : i₂ < i₁ := by
      by_contra hnot
      have heq : i₂ = i₁ := le_antisymm hi₂_le_i₁ (le_of_not_gt hnot)
      rw [heq] at hi₂_not_right
      exact hi₂_not_right hgv_i₁_right
    have hright_of_gt : ∀ {k : ℕ}, i₂ < k → k ≤ i₁ → isRight (gv k) := by
      intro k hk hk₁
      by_contra hnot
      exact hi₂_max k hk hk₁ hnot
    let x : V := gv i₂
    let u : V := gv (i₂ + 1)
    have hi₂1_le : i₂ + 1 ≤ i₁ := by omega
    have hi₂1_le_n : i₂ + 1 ≤ n := le_trans hi₂1_le hi₁_le
    have hx_not_right : ¬ isRight x := hi₂_not_right
    have hu_right : isRight u := hright_of_gt (by omega) hi₂1_le
    have hx_visits : ∀ p ≤ N, c p = x → b.right < p := by
      intro p hpN hcp
      have hvis := hvisit i₂ hi₂_le_n p hpN hcp
      have hble_lt : b.left < p := lt_trans hb.toIsRightBarrierShape.left_lt hvis.1
      by_contra hnot
      have hp_le_right : p ≤ b.right := le_of_not_gt hnot
      rcases lt_or_eq_of_le hp_le_right with hlt | heq
      · exact hx_not_right ⟨p, hpN, hcp, hble_lt, hlt⟩
      · have hx_eq : x = c b.left := by
          rw [← hcp, heq]
          exact hb.toIsRightBarrierShape.left_eq_right.symm
        have hble_visit : c b.left = gv i₂ := hx_eq.symm
        have hvis2 := hvisit i₂ hi₂_le_n b.left (by omega : b.left ≤ N) hble_visit
        have hblt : b.left < s₀ := hb.toIsRightBarrierShape.left_lt
        have := hvis2.1
        omega
    have hu_visits : ∀ p ≤ N, c p = u → b.left < p ∧ p < b.right := by
      intro p hpN hcp
      exact right_all_visits hi₂1_le_n hu_right p hpN hcp
    have hx_cond : ∀ p ≤ N, c p = x → s₀ < p ∧ ¬ (b.left ≤ p ∧ p ≤ b.right) := by
      intro p hpN hcp
      have hvis := hvisit i₂ hi₂_le_n p hpN hcp
      have hgt := hx_visits p hpN hcp
      refine ⟨hvis.1, ?_⟩
      intro hle
      omega
    let a := i₂ + 1
    have ha_le_i₁ : a ≤ i₁ := hi₂1_le
    have ha_le_n : a ≤ n := hi₂1_le_n
    have ha_le_n' : a ≤ W.length := ha_le_n
    have hω_left : W.getVert a = some u := by
      rw [hgv a]
    have hω_right : (W.drop a).getVert (i₁ - a) = some (c j) := by
      rw [SimpleGraph.Walk.drop_getVert]
      have hsum : a + (i₁ - a) = i₁ := Nat.add_sub_of_le ha_le_i₁
      rw [hsum, hgv i₁, hcj_gv]
    let ω : G.Walk (some u) (some (c j)) :=
      ((W.drop a).take (i₁ - a)).copy hω_left hω_right
    have hω_len : ω.length = i₁ - a := by
      simp only [ω, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length]
      have hle : i₁ - a ≤ W.length - a := by omega
      exact Nat.min_eq_left hle
    have hω_dist : G.dist (some x) (some (c j)) = i₁ - i₂ := by
      have h := hdist_gv_pair (i := i₂) (j := i₁) (by omega) hi₁_le
      rw [← hcj_gv] at h
      simpa [x] using h
    have hω : (ω.length : ℤ) + 1 = G.dist (some x) (some (c j)) := by
      rw [hω_len, hω_dist]
      have hnat : (i₁ - a) + 1 = i₁ - i₂ := by omega
      exact_mod_cast hnat
    have hnoneω : none ∉ ω.support := by
      intro hmem
      have hmem₀ : none ∈ ((W.drop a).take (i₁ - a)).support := by
        simpa [ω, SimpleGraph.Walk.support_copy] using hmem
      simp only [SimpleGraph.Walk.support_take,
        SimpleGraph.Walk.drop_support_eq_support_drop_min] at hmem₀
      exact hnoneW (List.mem_of_mem_drop (List.mem_of_mem_take hmem₀))
    have hω_getVert : ∀ {m : ℕ}, m ≤ ω.length →
        ω.getVert m = W.getVert (a + m) := by
      intro m hm
      have hm' : m ≤ i₁ - a := by rw [← hω_len]; exact hm
      simp only [ω, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
        SimpleGraph.Walk.drop_getVert]
      rw [Nat.min_eq_right hm']
    have hfirst_ω : ∀ w, some w = some x ∨ some w ∈ ω.support → w ≠ c j →
        ∀ p, (∀ p' < p, ℓ (c p) < ℓ (c p')) → c p ≠ w := by
      intro w hw hwcj p hpfirst hcpw
      have hle_idx : ∃ k, k ≤ n ∧ w = gv k ∧ k < i₁ := by
        rcases hw with hwx | hwmem
        · have : w = x := Option.some.inj hwx
          exact ⟨i₂, hi₂_le_n, by rw [this], hi₂_lt_i₁⟩
        · obtain ⟨m, hget, hmle⟩ :=
            SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hwmem
          have hm_le : m ≤ ω.length := hmle
          have hget' : W.getVert (a + m) = some w := by
            rw [← hω_getVert hm_le, hget]
          have hw_eq : w = gv (a + m) := by
            have : some (gv (a + m)) = some w := by
              rw [← hgv (a + m), hget']
            exact (Option.some.inj this).symm
          have hk_le_i₁ : a + m ≤ i₁ := by
            have : m ≤ i₁ - a := hm_le.trans_eq hω_len
            omega
          have hk_lt : a + m < i₁ := by
            by_contra hnot
            have hle : i₁ ≤ a + m := le_of_not_gt hnot
            have heq : a + m = i₁ := le_antisymm hk_le_i₁ hle
            have hw_cj : w = c j := by
              rw [hw_eq, heq, ← hcj_gv]
            exact hwcj hw_cj
          exact ⟨a + m, le_trans hk_le_i₁ hi₁_le, hw_eq, hk_lt⟩
      obtain ⟨k, hk_le_n, hw_eq, hk_lt_i₁⟩ := hle_idx
      have hpN : p ≤ N := le_of_lt (first_position_lt h hN hpfirst)
      have hPk : P k := ⟨p, hpN, by rw [hcpw, hw_eq], hpfirst⟩
      have hle := hP_min k hk_le_n hPk
      omega
    have hu_ω : ∀ w, some w ∈ ω.support → ∀ p ≤ N, c p = w →
        s₀ < p ∧ b.left < p ∧ p < b.right := by
      intro w hwmem p hpN hcp
      obtain ⟨m, hget, hmle⟩ :=
        SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hwmem
      have hm_le : m ≤ ω.length := hmle
      have hget' : W.getVert (a + m) = some w := by
        rw [← hω_getVert hm_le, hget]
      have hw_eq : w = gv (a + m) := by
        have : some (gv (a + m)) = some w := by
          rw [← hgv (a + m), hget']
        exact (Option.some.inj this).symm
      have hk_le_i₁ : a + m ≤ i₁ := by
        have : m ≤ i₁ - a := hm_le.trans_eq hω_len
        omega
      have hk_gt_i₂ : i₂ < a + m := by omega
      have hk_right : isRight (gv (a + m)) := hright_of_gt hk_gt_i₂ hk_le_i₁
      have hk_le_n : a + m ≤ n := le_trans hk_le_i₁ hi₁_le
      have hcp_gv : c p = gv (a + m) := by rw [hcp, hw_eq]
      have hvis := hvisit (a + m) hk_le_n p hpN hcp_gv
      have hmemR := right_all_visits hk_le_n hk_right p hpN hcp_gv
      exact ⟨hvis.1, hmemR.1, hmemR.2⟩
    have hfinal : (G.dist (some z) (some (c s₁)) : ℤ) + (ε : ℤ) + (y' - y) ≤
        (G.dist (some z) (some (c j)) : ℤ) + (δ : ℤ) := by
      by_cases htarget : ∃ p ≤ N, c p = x ∧ IsCyclicTarget c N ℓ p (some u)
      · obtain ⟨p, hpN, hcp_x, hcyc⟩ := htarget
        have hp_gt_right : b.right < p := hx_visits p hpN hcp_x
        obtain ⟨hlabu, hcases⟩ :=
          IsCyclicCornerGraph.exists_of_isCyclicTarget h hpN hcyc
        have hu_and_idx : u = c j ∧ i₂ + 1 = i₁ := by
          rcases hcases with ⟨q, hpq, hqN, hcq, hminq⟩ |
              ⟨q, hqp, hcq, hminq₁, hminq₂⟩
          · exfalso
            have := hu_visits q hqN hcq
            omega
          · have hq_first : IsFirstPosition (fun p => ℓ (c p)) (ℓ u) q := by
              refine ⟨?_, ?_⟩
              · change ℓ (c q) = ℓ u
                rw [hcq]
              · intro k hk
                have hk_le := hminq₂ k hk
                have hl : ℓ (c p) = ℓ u + 1 := by
                  rw [hlabu]
                  ring
                change ℓ u < ℓ (c k)
                omega
            have hqN' : q ≤ N := le_trans hqp hpN
            have hPq : P (i₂ + 1) := by
              refine ⟨q, hqN', ?_, ?_⟩
              · rw [hcq]
              · intro p' hp'
                rw [hcq]
                exact hq_first.2 p' hp'
            have hle_i₁ : i₁ ≤ i₂ + 1 := hP_min (i₂ + 1) hi₂1_le_n hPq
            have heq : i₂ + 1 = i₁ := le_antisymm hi₂1_le hle_i₁
            have hu_eq : u = c j := by
              change gv (i₂ + 1) = c j
              rw [heq, ← hcj_gv]
            exact ⟨hu_eq, heq⟩
        obtain ⟨hu_eq_cj, hi₂1_eq⟩ := hu_and_idx
        have hcjm : ∀ p' ≤ N, c p' = c j → p' < m := by
          intro p' hp'N hcp'
          have hmem := hu_visits p' hp'N (hcp'.trans hu_eq_cj.symm)
          exact lt_of_lt_of_le hmem.2 hb.toIsRightBarrierShape.right_le
        let ωz : G.Walk (some z) (some x) := (W.take i₂).copy rfl (hgv i₂)
        have hωz_len : ωz.length = i₂ := by
          simp only [ωz, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length]
          exact Nat.min_eq_left hi₂_le_n
        have hzj_nat : G.dist (some z) (some (c j)) = i₁ := by
          have h := hdist_z_gv hi₁_le
          rw [← hcj_gv] at h
          exact h
        have hωz : (ωz.length : ℤ) + 1 = G.dist (some z) (some (c j)) := by
          rw [hωz_len, hzj_nat, ← hi₂1_eq]
          push_cast
          ring
        have hnoneωz : none ∉ ωz.support := by
          intro hmem
          have hmemW : none ∈ W.support := by
            dsimp [ωz] at hmem
            rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_take] at hmem
            exact List.mem_of_mem_take hmem
          exact hnoneW hmemW
        have hωz_getVert : ∀ {m : ℕ}, m ≤ ωz.length → ωz.getVert m = W.getVert m := by
          intro m hm
          have hm' : m ≤ i₂ := by rw [hωz_len] at hm; exact hm
          simp only [ωz, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert]
          rw [Nat.min_eq_right hm']
        have hu_z : ∀ w, some w ∈ ωz.support → ∀ p ≤ N, c p = w → p ≤ s₀' := by
          intro w hwmem p hpN hcp
          obtain ⟨m, hget, hmle⟩ :=
            SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hwmem
          have hget' : W.getVert m = some w := by
            rw [← hωz_getVert hmle, hget]
          have hw_eq : w = gv m := by
            have : some (gv m) = some w := by
              rw [← hgv m, hget']
            exact (Option.some.inj this).symm
          have hm_le_i₂ : m ≤ i₂ := by
            have : m ≤ ωz.length := hmle
            rwa [hωz_len] at this
          have hm_le_n : m ≤ n := le_trans hm_le_i₂ hi₂_le_n
          have hvis := hvisit m hm_le_n p hpN (by rw [hcp, hw_eq])
          exact hvis.2
        have hfirst_z : ∀ w, some w ∈ ωz.support → ∀ p,
            (∀ p' < p, ℓ (c p) < ℓ (c p')) → c p ≠ w := by
          intro w hwmem p hpfirst hcpw
          obtain ⟨m, hget, hmle⟩ :=
            SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hwmem
          have hget' : W.getVert m = some w := by
            rw [← hωz_getVert hmle, hget]
          have hw_eq : w = gv m := by
            have : some (gv m) = some w := by
              rw [← hgv m, hget']
            exact (Option.some.inj this).symm
          have hm_le_i₂ : m ≤ i₂ := by
            have : m ≤ ωz.length := hmle
            rwa [hωz_len] at this
          have hpN : p ≤ N := le_of_lt (first_position_lt h hN hpfirst)
          have hPm : P m := ⟨p, hpN, by rw [hcpw, hw_eq], hpfirst⟩
          have hle := hP_min m (le_trans hm_le_i₂ hi₂_le_n) hPm
          have hm_lt_i₁ : m < i₁ := lt_of_le_of_lt hm_le_i₂ hi₂_lt_i₁
          omega
        have hedge_z : ∃ p' ≤ N, (∀ q ≤ N, c q = c j → q < p') ∧ c p' = x ∧
            IsCyclicTarget c N ℓ p' (some (c j)) := by
          refine ⟨p, hpN, ?_, hcp_x, ?_⟩
          · intro q hqN hcq
            have hmem := hu_visits q hqN (hcq.trans hu_eq_cj.symm)
            omega
          · rwa [← hu_eq_cj]
        have hleft := h.dist_add_le_of_isLeftBarrier hN hG hm hmin hs' hs₁ hjpos hy hb'
          hcjm ωz hωz hnoneωz hz' hu_z hfirst_z hedge_z
        exact hleft
      · have hxu : G.Adj (some x) (some u) := by
          have h := W.adj_getVert_succ (i := i₂) (by omega : i₂ < W.length)
          rw [hgv i₂, hgv (i₂ + 1)] at h
          simpa [x, u] using h
        have hedge : ∀ p ≤ N, c p = x → ¬ IsCyclicTarget c N ℓ p (some u) := by
          intro p hpN hcp ht
          exact htarget ⟨p, hpN, hcp, ht⟩
        have hright := h.dist_add_le_of_isRightBarrier hN hG hm hmin hs hs₁ hjpos hy hb
          hxu ω hω hnoneω hx_cond hu_ω hfirst_ω hedge
        have hxz : (G.dist (some z) (some x) : ℤ) = (i₂ : ℤ) := by
          have h := hdist_z_gv hi₂_le_n
          simpa [x] using h
        have hzj : (G.dist (some z) (some (c j)) : ℤ) =
            (G.dist (some z) (some x) : ℤ) +
              (G.dist (some x) (some (c j)) : ℤ) := by
          have hzj_nat : G.dist (some z) (some (c j)) = i₁ := by
            have h := hdist_z_gv hi₁_le
            rw [← hcj_gv] at h
            exact h
          rw [hzj_nat, hxz, hω_dist, Nat.cast_sub (le_of_lt hi₂_lt_i₁)]
          ring
        have htri : (G.dist (some z) (some (c s₁)) : ℤ) ≤
            (G.dist (some z) (some x) : ℤ) +
              (G.dist (some x) (some (c s₁)) : ℤ) := by
          exact_mod_cast hconn.dist_triangle (u := some z) (v := some x)
            (w := some (c s₁))
        omega
    have hdist_cj_s : (y : ℤ) - y' ≤ (G.dist (some (c j)) (some (c s)) : ℤ) := by
      have h := IsCyclicCornerGraph.abs_sub_le_dist h hN hG (c j) (c s)
      have h' : |y' - y| ≤ (G.dist (some (c j)) (some (c s)) : ℤ) := by
        simpa [hs_lab] using h
      have h2 : -(y' - y) ≤ |y' - y| := neg_le_abs (y' - y)
      have h3 : y - y' = -(y' - y) := by ring
      rw [h3]
      exact le_trans h2 h'
    have hdist_cj_s_eq : (G.dist (some z) (some (c s)) : ℤ) =
        (G.dist (some z) (some (c j)) : ℤ) +
          (G.dist (some (c j)) (some (c s)) : ℤ) := by
      have h1 := hdist_z_gv hi₁_le
      have h2 := hdist_gv_s hi₁_le
      have hsum : G.dist (some z) (some (c s)) = n := hWlen.symm
      rw [← hcj_gv] at h1 h2
      rw [h1, h2, hsum, Nat.cast_sub hi₁_le]
      ring
    have hB_contra : (G.dist (some z) (some (c s₁)) : ℤ) + (ε : ℤ) ≤
        (G.dist (some z) (some (c s)) : ℤ) + (δ : ℤ) := by
      omega
    omega

end BrownianMap

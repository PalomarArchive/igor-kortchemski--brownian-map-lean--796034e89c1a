/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Barrier
public import BrownianMap.Quadrangulations.CyclicDistance
public import BrownianMap.Quadrangulations.TraversalTransfer
public import BrownianMap.Quadrangulations.SegmentRetract
public import BrownianMap.Quadrangulations.SegmentDistance
public import BrownianMap.Quadrangulations.LateralCrossing
public import BrownianMap.Quadrangulations.CutGraphDistance
public import BrownianMap.Quadrangulations.ContourSegment
public import BrownianMap.Quadrangulations.SliceTraversal

/-!
# Crossing a right barrier

Let a geodesic leave a vertex outside a right barrier of a labelled contour and reach the first
visit of a nearby label inside it. Under conditions on its first edge and on the vertices that it
avoids, it is, up to the error of the barrier, no shorter than the way through the first visit of
the label `y - ε`. -/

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

private lemma exists_first_label_in_block (h : IsLabelledContour c N ℓ) {a M : ℕ}
    (hMN : a + M ≤ N) {L : ℤ} (hstart : L ≤ ℓ (c a))
    (hex : ∃ p ≤ M, ℓ (c (a + p)) ≤ L) :
    ∃ t, a ≤ t ∧ t ≤ a + M ∧ ℓ (c t) = L ∧
      ∀ p, a ≤ p → p < t → L < ℓ (c p) := by
  let S : Set ℕ := {p | a ≤ p ∧ p ≤ a + M ∧ ℓ (c p) ≤ L}
  have hSne : S.Nonempty := by
    obtain ⟨p, hpM, hpL⟩ := hex
    exact ⟨a + p, Nat.le_add_right _ _, by omega, hpL⟩
  let t := sInf S
  have htS : t ∈ S := Nat.sInf_mem hSne
  have hta : a ≤ t := htS.1
  have htM : t ≤ a + M := htS.2.1
  have htle : ℓ (c t) ≤ L := htS.2.2
  have htlabel : ℓ (c t) = L := by
    by_cases htaeq : t = a
    · rw [htaeq] at htle ⊢
      omega
    · have hat : a < t := lt_of_le_of_ne hta (Ne.symm htaeq)
      let p := t - 1
      have hpa : a ≤ p := by omega
      have hpt : p < t := by omega
      have hpM : p ≤ a + M := by omega
      have hpN : p < N := by omega
      have hpnot : p ∉ S := by
        intro hpS
        have hle : t ≤ p := Nat.sInf_le hpS
        omega
      have hgt : L < ℓ (c p) := by
        have hnot : ¬ ℓ (c p) ≤ L := by
          intro hle
          exact hpnot ⟨hpa, hpM, hle⟩
        omega
      have hstep := h.abs_sub_le p hpN
      have hsucc : p + 1 = t := by omega
      rw [hsucc] at hstep
      have hstep_low := (abs_le.mp hstep).1
      omega
  refine ⟨t, hta, htM, htlabel, ?_⟩
  intro p hpa hpt
  have hpM : p ≤ a + M := by omega
  have hpnot : p ∉ S := by
    intro hpS
    have hle : t ≤ p := Nat.sInf_le hpS
    omega
  have hnotle : ¬ ℓ (c p) ≤ L := by
    intro hle
    exact hpnot ⟨hpa, hpM, hle⟩
  omega

private lemma rotate_block_eq {N m a p : ℕ} (hm : m ≤ N) (hap : a + p < N) :
    (m + (a + N - m + p)) % N = a + p := by
  have hma : m + (a + N - m + p) = a + N + p := by omega
  have hma' : a + N + p = a + p + N := by omega
  rw [hma, hma', Nat.add_mod_right]
  exact Nat.mod_eq_of_lt hap

private lemma rotate_pos_eq {N m r : ℕ} (hm : m ≤ N) (hr : r < N) :
    (m + (r + N - m)) % N = r := by
  have h : m + (r + N - m) = r + N := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- **Crossing a right barrier.** Let a geodesic go from `x`, visited only after `s₀` and outside
the part of the contour of the barrier, to the vertex of the first position `j` of a label close to
`y`. Suppose that all its vertices except `x` are visited after `s₀` and in this part only, that its
first edge is drawn from the second vertex, and that it avoids the first vertices of the other
labels. Then the way to `c j` is, up to `δ`, at least as long as the way through the vertex of the
first position `s₁` of the label `y - ε`. -/
theorem IsLabelledContour.dist_add_le_of_isRightBarrier (h : IsLabelledContour c N ℓ)
    (hN : 0 < N) (hG : IsCyclicCornerGraph c N ℓ G) (hm : m ≤ N)
    (hmin : ∀ v, ℓ (c m) ≤ ℓ v)
    {s₀ s s₁ j : ℕ} {y' : ℤ} {b : BarrierData}
    (hs : IsFirstPosition (fun p => ℓ (c p)) y s)
    (hs₁ : IsFirstPosition (fun p => ℓ (c p)) (y - ε) s₁)
    (hj : IsFirstPosition (fun p => ℓ (c p)) y' j)
    (hy : |y' - y| < ε) (hb : IsRightBarrier c ℓ y ε δ s₀ s m b)
    {x u : V} (hxu : G.Adj (some x) (some u)) (ω : G.Walk (some u) (some (c j)))
    (hω : (ω.length : ℤ) + 1 = G.dist (some x) (some (c j))) (hnone : none ∉ ω.support)
    (hx : ∀ p ≤ N, c p = x → s₀ < p ∧ ¬ (b.left ≤ p ∧ p ≤ b.right))
    (hu : ∀ v, some v ∈ ω.support → ∀ p ≤ N, c p = v →
      s₀ < p ∧ b.left < p ∧ p < b.right)
    (hfirst : ∀ v, some v = some x ∨ some v ∈ ω.support → v ≠ c j →
      ∀ p, (∀ p' < p, ℓ (c p) < ℓ (c p')) → c p ≠ v)
    (hedge : ∀ p ≤ N, c p = x → ¬ IsCyclicTarget c N ℓ p (some u)) :
    (G.dist (some x) (some (c s₁)) : ℤ) + ε + (y' - y) ≤
      G.dist (some x) (some (c j)) + δ := by
  classical
  -- Basic consequences of the hypotheses.
  have hy_abs : -(ε : ℤ) < y' - y ∧ y' - y < (ε : ℤ) := abs_lt.mp hy
  have hεpos : 0 < ε := by
    have h0 : (0 : ℤ) < (ε : ℤ) := by omega
    exact_mod_cast h0
  have hdrop_ge : (b.low : ℤ) + ε ≤ b.drop := by
    have hnat : b.low + ε ≤ b.drop := by
      simpa [Nat.add_comm] using hb.isAdmissible.add_low_le
    exact_mod_cast hnat
  have hdrop_le : b.drop + ε ≤ b.high := hb.isAdmissible.drop_add_le
  have hhigh_le : b.high ≤ b.depth := hb.isAdmissible.high_le_depth
  have htwo_drop : 2 * b.drop + b.rise + ε ≤ b.high :=
    hb.isAdmissible.two_mul_drop_add_le
  have hleft_lt : b.left < s₀ := hb.toIsRightBarrierShape.left_lt
  have hle_start : s ≤ b.start := hb.toIsRightBarrierShape.le_start
  have hstart_add_lt : b.start + b.length < b.right :=
    hb.toIsRightBarrierShape.start_add_lt
  have hright_le : b.right ≤ m := hb.toIsRightBarrierShape.right_le
  have hleft_eq_right : c b.left = c b.right := hb.toIsRightBarrierShape.left_eq_right
  have hlabel_right_le : ℓ (c b.right) ≤ y + b.rise :=
    hb.toIsRightBarrierShape.label_right_le
  have hstart_eq : c b.start = c (b.start + b.length) :=
    hb.toIsRightBarrierShape.start_eq
  have hexists_visit : ∃ p < s₀, c p = c b.start :=
    hb.toIsRightBarrierShape.exists_visit
  have hisDepth : IsDepth (contourSegment c b.start b.length) (ℓ ∘ Subtype.val) b.depth :=
    hb.toIsRightBarrierShape.isDepth
  have hlabel_start_eq : ℓ (c b.start) = y - b.drop + b.depth :=
    hb.toIsRightBarrierShape.label_start_eq
  have hlt_label : ∀ p, s ≤ p → p ≤ b.start →
      y - b.drop + b.low < ℓ (c p) :=
    hb.toIsRightBarrierShape.lt_label
  have hle_label : ∀ p, b.start + b.length ≤ p → p ≤ b.right →
      y - b.drop ≤ ℓ (c p) :=
    hb.toIsRightBarrierShape.le_label
  have hMN : b.start + b.length ≤ N := by omega
  have haN : b.start ≤ N := by omega
  have hj1 : ℓ (c j) = y' := hj.1
  have hj2 : ∀ p < j, y' < ℓ (c p) := hj.2

  -- The minimum of the block and its label.
  obtain ⟨vmin, hvmin⟩ := Set.mem_range.mp hisDepth.1
  obtain ⟨rmin, hrminM, hrminv⟩ := vmin.2
  have hroot_label :
      ℓ ((contourSegment c b.start b.length 0 : {v // ∃ q ≤ b.length, c (b.start + q) = v}) :
        V) = ℓ (c b.start) := by
    change ℓ (c (b.start + min 0 b.length)) = ℓ (c b.start)
    simp
  have hmin_block_label : ℓ (c (b.start + rmin)) = y - b.drop := by
    have hv : ℓ (vmin : V) = y - b.drop := by
      have h := hvmin
      simp only [Function.comp_apply] at h
      rw [h, hroot_label, hlabel_start_eq]
      omega
    rw [hrminv]
    exact hv
  have hblock_labels : ∀ q ≤ b.length, y - b.drop ≤ ℓ (c (b.start + q)) := by
    intro q hq
    have hle := hisDepth.2 (Set.mem_range_self (contourSegment c b.start b.length q))
    simp only [Function.comp_apply] at hle
    rw [hroot_label, hlabel_start_eq] at hle
    have hcoeeq : ℓ ((contourSegment c b.start b.length q :
        {v // ∃ q ≤ b.length, c (b.start + q) = v}) : V) = ℓ (c (b.start + q)) := by
      rw [coe_contourSegment c b.start hq]
    rw [hcoeeq] at hle
    omega
  have hp₀ : ∃ p₀, b.start ≤ p₀ ∧ p₀ ≤ b.start + b.length ∧
      ℓ (c p₀) = y - b.drop :=
    ⟨b.start + rmin, Nat.le_add_right _ _, by omega, hmin_block_label⟩

  -- Labels on `[0, b.right]` are at least `y - b.drop`.
  have hlabels_to_right : ∀ p ≤ b.right, y - b.drop ≤ ℓ (c p) := by
    intro p hp
    by_cases hps : p < s
    · have hy_lt := hs.2 p hps
      have : y - b.drop ≤ y := by
        have : (b.drop : ℤ) ≥ 0 := Int.natCast_nonneg _
        omega
      exact le_trans this hy_lt.le
    · by_cases hpa : p ≤ b.start
      · have hlt := hlt_label p (le_of_not_gt hps) hpa
        have hQ : (0 : ℤ) ≤ b.low := Int.natCast_nonneg _
        omega
      · by_cases hpm : p ≤ b.start + b.length
        · have hp' : p = b.start + (p - b.start) := by omega
          have hq : p - b.start ≤ b.length := by omega
          rw [hp']
          exact hblock_labels (p - b.start) hq
        · exact hle_label p (le_of_lt (not_le.mp hpm)) hp

  -- The first position `j` is in the block range, hence at most `N`.
  have hy_gt_min : y - b.drop < y' := by
    have h1 : (b.drop : ℤ) ≥ (ε : ℤ) := by
      have := hdrop_ge
      have hQ : (0 : ℤ) ≤ b.low := Int.natCast_nonneg _
      omega
    omega
  have hj_lt_p₀ : ∀ p₀, b.start ≤ p₀ → p₀ ≤ b.start + b.length →
      ℓ (c p₀) = y - b.drop → j < p₀ := by
    intro p₀ _ _ hp₀
    by_contra hnot
    have hle : p₀ ≤ j := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | hEq
    · have hlt' : y' < ℓ (c p₀) := by simpa using hj.2 p₀ hlt
      omega
    · rw [hEq] at hp₀
      have hj1 : ℓ (c j) = y' := hj.1
      omega
  obtain ⟨p₀, hp₀a, hp₀M, hp₀label⟩ := hp₀
  have hj_lt_p₀' : j < p₀ := hj_lt_p₀ p₀ hp₀a hp₀M hp₀label
  have hj_lt_am : j < b.start + b.length := by omega
  have hjN : j ≤ N := by omega

  -- The geodesic from `x` to `c j`.
  have hconn : G.Connected := IsCyclicCornerGraph.connected_of_pos h hN hG
  let Γ : G.Walk (some x) (some (c j)) := SimpleGraph.Walk.cons hxu ω
  have hΓlen : Γ.length = ω.length + 1 := by simp [Γ]
  have hΓdist : Γ.length = G.dist (some x) (some (c j)) := by
    rw [hΓlen]
    have hω' : ((ω.length + 1 : ℕ) : ℤ) = G.dist (some x) (some (c j)) := by
      push_cast
      exact hω
    exact_mod_cast hω'
  have hnoneΓ : none ∉ Γ.support := by
    simp [Γ, SimpleGraph.Walk.support_cons, hnone]
  let v : ℕ → V := fun i => (Γ.getVert i).getD x
  have hv : ∀ i, Γ.getVert i = some (v i) := by
    intro i
    have hmem := Γ.getVert_mem_support i
    cases hget : Γ.getVert i with
    | none => exact False.elim (hnoneΓ (hget ▸ hmem))
    | some w => simp [v, hget]
  have hv0 : v 0 = x := by
    have h : some (v 0) = some x := by
      rw [← hv 0]
      rfl
    exact Option.some.inj h
  have hvn : v (ω.length + 1) = c j := by
    have h : some (v (ω.length + 1)) = some (c j) := by
      rw [← hv (ω.length + 1)]
      rw [show ω.length + 1 = Γ.length by rw [hΓlen]]
      exact Γ.getVert_length
    exact Option.some.inj h
  have hv1 : v 1 = u := by
    have h : some (v 1) = some u := by
      rw [← hv 1]
      simp [Γ]
    exact Option.some.inj h
  have hv_mem_ω : ∀ i, 1 ≤ i → some (v i) ∈ ω.support := by
    intro i hi
    obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    subst hk
    have hget : Γ.getVert (k + 1) = ω.getVert k := by simp [Γ]
    rw [← hv (k + 1), hget]
    exact ω.getVert_mem_support k
  have hadj_v : ∀ i < Γ.length, G.Adj (some (v i)) (some (v (i + 1))) := by
    intro i hi
    have h1 := Γ.adj_getVert_succ hi
    simpa [hv i, hv (i + 1)] using h1

  -- Step 1: the first edge is drawn from `u`.
  have hstep1 : ∃ i q, i < N ∧ c i = u ∧ IsCyclicTarget c N ℓ i (some x) ∧
      i < q ∧ q ≤ N ∧ c q = x ∧ (∀ p, i ≤ p → p < q → ℓ (c i) ≤ ℓ (c p)) ∧
      s₀ < i ∧ b.left < i ∧ i < b.right ∧ s₀ < q ∧ b.right < q ∧ q ≤ m ∧
      (∀ p, s ≤ p → p ≤ b.start → y - b.drop + b.low < ℓ (c p)) ∧
      ℓ x = ℓ u - 1 ∧ ℓ u ≤ y + b.rise := by
    rcases (hG (some x) (some u)).1 hxu with ⟨i, hiN, hcase⟩
    rcases hcase with ⟨hxi, ht⟩ | ⟨hui, ht⟩
    · have hci : c i = x := Option.some.inj hxi.symm
      exact False.elim (hedge i hiN.le hci ht)
    · have hci : c i = u := Option.some.inj hui.symm
      have hmem_u : some u ∈ ω.support := by
        have h := hv_mem_ω 1 le_rfl
        rwa [hv1] at h
      have hu_i := hu u hmem_u i hiN.le hci
      have hux := IsCyclicCornerGraph.exists_of_isCyclicTarget h hiN.le ht
      rcases hux with ⟨hlabx, hdir | haround⟩
      · rcases hdir with ⟨q, hiq, hqN, hcq, hqbound⟩
        have hxq := hx q hqN (by rw [hcq])
        have hq_gt_right : b.right < q := by
          by_contra hle
          exact hxq.2 ⟨by omega, by omega⟩
        have hq_le_m : q ≤ m := by
          by_contra hnot
          have hm_lt_q : m < q := Nat.lt_of_not_ge hnot
          have him : i ≤ m := by omega
          have hle1 := hqbound m him hm_lt_q
          have hle2 := hmin x
          omega
        have hlu_le : ℓ u ≤ y + b.rise := by
          have hi_le : i ≤ b.right := le_of_lt hu_i.2.2
          have hbr_lt_q : b.right < q := hq_gt_right
          have hle1 := hqbound b.right hi_le hbr_lt_q
          rw [hci] at hle1
          have hle2 := hlabel_right_le
          omega
        have hlabx' : ℓ x = ℓ u - 1 := by
          rw [hci] at hlabx
          exact hlabx
        exact ⟨i, q, hiN, hci, ht, hiq, hqN, hcq, hqbound, hu_i.1, hu_i.2.1, hu_i.2.2,
          hxq.1, hq_gt_right, hq_le_m, hlt_label, hlabx', hlu_le⟩
      · rcases haround with ⟨q, hqi, hcq, hqright, hqleft⟩
        have hxq : c q = x := hcq
        have hx_ne_cj : x ≠ c j := by
          intro hEq
          have hcvisit := hu (c j) (ω.end_mem_support) q (by omega) (by rw [hxq, hEq])
          have hxq_prop := hx q (by omega) hxq
          exact hxq_prop.2 ⟨le_of_lt hcvisit.2.1, le_of_lt hcvisit.2.2⟩
        have hfirstq : ∀ p' < q, ℓ (c q) < ℓ (c p') := by
          intro p' hp'
          have hle := hqleft p' hp'
          rw [hcq]
          omega
        have hne := hfirst x (Or.inl rfl) hx_ne_cj q hfirstq
        exact False.elim (hne hxq)
  obtain ⟨i, q, hiN, hci, hit, hiq, hqN, hcq, hqbound, hs0i, hlefti, hiright,
    hs0q, hq_right, hq_m, hltlab, hlx, hlu_le⟩ := hstep1

  -- Step 2: the last vertex of the path that is visited after the start of the block.
  let late : ℕ → Prop := fun t => ∃ p, b.start + b.length ≤ p ∧ p ≤ m ∧ c p = v t
  have hlate0 : late 0 := by
    refine ⟨q, ?_, hq_m, by rw [hv0, hcq]⟩
    omega
  have hnotlate_n : ¬ late (ω.length + 1) := by
    rintro ⟨p₂, hp₂_ge, hp₂_le_m, hp₂_eq⟩
    rw [hvn] at hp₂_eq
    have hp₂N : p₂ ≤ N := le_trans hp₂_le_m hm
    obtain ⟨p₁, hp₁_lt, hp₁_eq⟩ := hexists_visit
    have hj_visit_hu := hu (c j) (ω.end_mem_support) j hjN rfl
    have hs0j : s₀ < j := hj_visit_hu.1
    have hp₁_lt_j : p₁ < j := lt_trans hp₁_lt hs0j
    have hroot : c p₁ = c (b.start + b.length) := by
      rw [hp₁_eq, hstart_eq]
    have hcj_eq_root : c j = c b.start := by
      by_cases hp₂_eq_am : p₂ = b.start + b.length
      · have h1 : c j = c (b.start + b.length) := by
          rw [← hp₂_eq, hp₂_eq_am]
        rw [h1, ← hstart_eq]
      · have hp₂_gt : b.start + b.length < p₂ :=
          lt_of_le_of_ne hp₂_ge (Ne.symm hp₂_eq_am)
        have hceq : c p₁ = c j :=
          h.eq_of_lt p₁ (b.start + b.length) j p₂ hp₁_lt_j hj_lt_am hp₂_gt hp₂N
            hroot hp₂_eq.symm
        rw [← hceq, hroot, ← hstart_eq]
    have hca_visit : c b.start = c j := hcj_eq_root.symm
    have hs0a : s₀ < b.start := by
      exact (hu (c j) (ω.end_mem_support) b.start haN hca_visit).1
    have hp₁N : p₁ ≤ N := by omega
    have hp₁_visit : c p₁ = c j := by
      rw [hp₁_eq, hca_visit]
    have := (hu (c j) (ω.end_mem_support) p₁ hp₁N hp₁_visit).1
    omega
  obtain ⟨i₁, hi₁_le, hlate_i₁, hnotlate_after⟩ :=
    exists_last_le (n := ω.length + 1) (P := late)
      ⟨0, Nat.zero_le _, hlate0⟩
  have hi₁_lt : i₁ < ω.length + 1 := by
    rcases lt_or_eq_of_le hi₁_le with hlt | hEq
    · exact hlt
    · exfalso
      apply hnotlate_n
      rw [← hEq]
      exact hlate_i₁
  let x' := v i₁
  let w' := v (i₁ + 1)
  have hx'w'_adj : G.Adj (some x') (some w') := by
    have h := hadj_v i₁ (by rw [hΓlen]; exact hi₁_lt)
    simpa [x', w'] using h
  have hw'_visits : ∀ p ≤ N, c p = w' → p < b.start + b.length := by
    intro p hpN hcp
    have hmemw : some w' ∈ ω.support := by
      have := hv_mem_ω (i₁ + 1) (by omega)
      simpa [w'] using this
    have huw := hu w' hmemw p hpN hcp
    by_contra hnot
    have hge : b.start + b.length ≤ p := le_of_not_gt hnot
    have hlp : late (i₁ + 1) := ⟨p, hge, le_trans (le_of_lt huw.2.2) hright_le, hcp⟩
    exact hnotlate_after (i₁ + 1) (by omega) (by omega) hlp
  have hx'_visits : ∀ p ≤ N, c p = x' → b.start + b.length < p := by
    intro p hpN hcp
    by_cases hi0 : i₁ = 0
    · have hxeq : x' = x := by
        dsimp [x']
        rw [hi0, hv0]
      have hxprop := hx p hpN (by rw [hcp, hxeq])
      have hleft_lt_p : b.left < p := lt_trans hleft_lt hxprop.1
      have hp_gt_right : b.right < p := by
        by_contra hnot
        exact hxprop.2 ⟨le_of_lt hleft_lt_p, by omega⟩
      omega
    · have hmemx : some x' ∈ ω.support := by
        have := hv_mem_ω i₁ (by omega)
        simpa [x'] using this
      have hxprop := hu x' hmemx p hpN hcp
      have hs0p : s₀ < p := hxprop.1
      by_contra hnot
      have hp_le_am : p ≤ b.start + b.length := le_of_not_gt hnot
      obtain ⟨p₂, hp₂_ge, hp₂_le_m, hp₂_eqx⟩ := hlate_i₁
      have hp₂N : p₂ ≤ N := le_trans hp₂_le_m hm
      obtain ⟨r₁, hr₁_lt, hr₁_eq⟩ := hexists_visit
      have hr₁_lt_p : r₁ < p := lt_trans hr₁_lt hs0p
      have hx_eq_root : x' = c b.start := by
        by_cases hpm : p = b.start + b.length
        · rw [← hcp, hpm]
          exact hstart_eq.symm
        · have hp_lt_am : p < b.start + b.length := lt_of_le_of_ne hp_le_am hpm
          by_cases hp₂_eq_am : p₂ = b.start + b.length
          · change v i₁ = c b.start
            rw [← hp₂_eqx, hp₂_eq_am]
            exact hstart_eq.symm
          · have hp₂_gt : b.start + b.length < p₂ :=
              lt_of_le_of_ne hp₂_ge (Ne.symm hp₂_eq_am)
            have hroot : c r₁ = c (b.start + b.length) := by
              rw [hr₁_eq, hstart_eq]
            have hceq : c r₁ = c p :=
              h.eq_of_lt r₁ (b.start + b.length) p p₂ hr₁_lt_p hp_lt_am hp₂_gt hp₂N
                hroot (hcp.trans hp₂_eqx.symm)
            calc x' = c p := hcp.symm
              _ = c r₁ := hceq.symm
              _ = c b.start := hr₁_eq
      have hr₁_visit : c r₁ = x' := by
        rw [hr₁_eq, ← hx_eq_root]
      have hr₁N : r₁ ≤ N := by omega
      have := (hu x' hmemx r₁ hr₁N hr₁_visit).1
      omega
  have hedge_x' : ∀ p ≤ N, c p = x' → ¬ IsCyclicTarget c N ℓ p (some w') := by
    intro p hpN hcp ht
    by_cases hi0 : i₁ = 0
    · have hxeq : x' = x := by
        dsimp [x']
        rw [hi0, hv0]
      have hweq : w' = u := by
        dsimp [w']
        rw [hi0]
        exact hv1
      have hcp' : c p = x := by rw [hcp, hxeq]
      have ht' : IsCyclicTarget c N ℓ p (some u) := by
        rw [hweq] at ht
        exact ht
      exact hedge p hpN hcp' ht'
    · have hmemx : some x' ∈ ω.support := by
        have := hv_mem_ω i₁ (by omega)
        simpa [x'] using this
      have huw := hu x' hmemx p hpN hcp
      have hp_gt_am : b.start + b.length < p := hx'_visits p hpN hcp
      have hp_le_m : p ≤ m := le_trans (le_of_lt huw.2.2) hright_le
      rcases IsCyclicCornerGraph.exists_of_isCyclicTarget h hpN ht with ⟨hlabw, hdir | haround⟩
      · rcases hdir with ⟨r, hpr, hrN, hcr, hbound⟩
        have hr_vis : r < b.start + b.length := hw'_visits r hrN hcr
        omega
      · rcases haround with ⟨r, hrp, hcr, hrright, hrleft⟩
        have hle_m : ℓ x' ≤ ℓ (c m) := by
          have h := hrright m hp_le_m hm
          rw [hcp] at h
          exact h
        have hminw : ℓ (c m) ≤ ℓ w' := hmin w'
        have hlabw' : ℓ w' = ℓ x' - 1 := by
          rw [hcp] at hlabw
          exact hlabw
        omega
  have hdraw_w' : ∃ q', q' < N ∧ c q' = w' ∧ IsCyclicTarget c N ℓ q' (some x') := by
    rcases (hG (some x') (some w')).1 hx'w'_adj with ⟨p, hpN, hcase⟩
    rcases hcase with ⟨hxp, ht⟩ | ⟨hwp, ht⟩
    · have hcp : c p = x' := Option.some.inj hxp.symm
      exact False.elim (hedge_x' p hpN.le hcp ht)
    · have hcp : c p = w' := Option.some.inj hwp.symm
      exact ⟨p, hpN, hcp, ht⟩
  obtain ⟨q', hq'N, hq'c, hq't⟩ := hdraw_w'
  have hq'Nle : q' ≤ N := le_of_lt hq'N
  have hq'_lt_am : q' < b.start + b.length := hw'_visits q' hq'Nle hq'c
  rcases IsCyclicCornerGraph.exists_of_isCyclicTarget h hq'Nle hq't with
    ⟨hlabx'w', hdir | haround⟩
  · rcases hdir with ⟨p', hqp, hp'N, hp'c, hp'bound⟩
    have hlab_x_w : ℓ x' = ℓ w' - 1 := by
      rw [hq'c] at hlabx'w'
      exact hlabx'w'
    have hp'_gt_am : b.start + b.length < p' := hx'_visits p' hp'N hp'c
    have hlab_bound : ∀ k, q' ≤ k → k < p' → ℓ w' ≤ ℓ (c k) := by
      intro k hqk hkp
      have h := hp'bound k hqk hkp
      rwa [hq'c] at h
    have hp'_le_m : p' ≤ m := by
      by_contra hnot
      have hm_lt_p' : m < p' := Nat.lt_of_not_ge hnot
      have hq'_le_m : q' ≤ m := by omega
      have hle1 := hlab_bound m hq'_le_m hm_lt_p'
      have hle2 := hmin x'
      omega
    have hsegtime_p' : IsSegmentTime c ℓ b.start b.length p' := by
      refine ⟨by omega, Or.inr ?_⟩
      intro k hk_ge hk_lt
      have hle := hlab_bound k (by omega) hk_lt
      have hpc : ℓ (c p') = ℓ x' := by rw [hp'c]
      omega
    -- Step 3: the heights of the vertices of the geodesic.
    have hdist_ub : (G.dist (some u) (some (c j)) : ℤ) ≤
        ℓ u + y' - 2 * (y - (b.drop : ℤ)) + 2 := by
      rcases le_total i j with hij | hji
      · have hdl := IsCyclicCornerGraph.dist_le_add_sub h hN hG hij hjN
          (a := y - (b.drop : ℤ)) (by
            intro k hik hkj
            exact hlabels_to_right k (by omega))
        rw [hci, hj1] at hdl
        exact hdl
      · have hdl := IsCyclicCornerGraph.dist_le_add_sub h hN hG hji hiN.le
          (a := y - (b.drop : ℤ)) (by
            intro k hjk hki
            exact hlabels_to_right k (by omega))
        rw [SimpleGraph.dist_comm] at hdl
        rw [hci, hj1] at hdl
        simpa [add_comm] using hdl
    have hdist_xcj : G.dist (some x) (some (c j)) = ω.length + 1 := by
      rw [← hΓdist, hΓlen]
    have hconn_x : G.dist (some x) (some (c j)) ≤ 1 + G.dist (some u) (some (c j)) := by
      have htri := hconn.dist_triangle (u := some x) (v := some u) (w := some (c j))
      have hxu1 : G.dist (some x) (some u) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hxu
      omega
    have hω_geod : ω.length = G.dist (some u) (some (c j)) := by
      have hle := SimpleGraph.dist_le ω
      omega
    have hlabel_vt : ∀ t, 1 ≤ t → t ≤ ω.length + 1 →
        ℓ (v t) ≤ y + (b.rise : ℤ) + ε + b.drop := by
      intro t ht1 htn
      have htle : t - 1 ≤ ω.length := by omega
      obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      subst hk
      have hget : ω.getVert k = some (v (k + 1)) := by
        rw [← hv (k + 1)]
        simp [Γ]
      have hgeod := dist_getVert_eq_of_geodesic hconn ω hω_geod htle
      have hk1 : k + 1 - 1 = k := by omega
      rw [hk1] at hgeod
      have hdu : G.dist (some u) (some (v (k + 1))) = k := by
        have h := hgeod.2
        rwa [hget] at h
      have hdvj : G.dist (some (v (k + 1))) (some (c j)) = ω.length - k := by
        have h := hgeod.1
        rwa [hget] at h
      have hsumdist : G.dist (some u) (some (v (k + 1))) +
          G.dist (some (v (k + 1))) (some (c j)) = G.dist (some u) (some (c j)) := by
        rw [hdu, hdvj, hω_geod]
        omega
      have hlu_abs : |ℓ u - ℓ (v (k + 1))| ≤
          (G.dist (some u) (some (v (k + 1))) : ℤ) :=
        IsCyclicCornerGraph.abs_sub_le_dist h hN hG u (v (k + 1))
      have hlv_abs : |ℓ (v (k + 1)) - y'| ≤
          (G.dist (some (v (k + 1))) (some (c j)) : ℤ) := by
        have h := IsCyclicCornerGraph.abs_sub_le_dist h hN hG (v (k + 1)) (c j)
        rwa [hj1] at h
      have h1 : ℓ (v (k + 1)) - ℓ u ≤
          (G.dist (some u) (some (v (k + 1))) : ℤ) := by
        have habs : |ℓ (v (k + 1)) - ℓ u| ≤
            (G.dist (some u) (some (v (k + 1))) : ℤ) := by
          rw [abs_sub_comm]
          exact hlu_abs
        exact le_trans (le_abs_self _) habs
      have h2 : ℓ (v (k + 1)) - y' ≤
          (G.dist (some (v (k + 1))) (some (c j)) : ℤ) :=
        le_trans (le_abs_self _) hlv_abs
      have hsumdist_int :
          (G.dist (some u) (some (v (k + 1))) : ℤ) +
            (G.dist (some (v (k + 1))) (some (c j)) : ℤ) =
          (G.dist (some u) (some (c j)) : ℤ) := by
        exact_mod_cast hsumdist
      have h2lt : 2 * ℓ (v (k + 1)) ≤
          2 * ℓ u + 2 * y' - 2 * (y - (b.drop : ℤ)) + 2 := by omega
      have hA : (b.drop : ℤ) = (b.drop : ℤ) := rfl
      have hyε : y' - y ≤ (ε : ℤ) - 1 := by omega
      omega
    have hi''_upper : ℓ x' - (y - (b.drop : ℤ)) ≤
        2 * (b.drop : ℤ) + (b.rise : ℤ) + (ε : ℤ) := by
      by_cases hi0 : i₁ = 0
      · have hxeq : x' = x := by
          dsimp [x']
          rw [hi0, hv0]
        rw [hxeq, hlx]
        have hlu_y : ℓ u ≤ y + (b.rise : ℤ) := hlu_le
        have hA0 : (0 : ℤ) ≤ b.drop := Int.natCast_nonneg _
        have hε0 : (0 : ℤ) ≤ ε := Int.natCast_nonneg _
        omega
      · have hbnd := hlabel_vt i₁ (by omega) (by omega)
        dsimp [x']
        omega
    have hi''_le_B : ℓ x' - (y - (b.drop : ℤ)) ≤ (b.high : ℤ) := by
      have htwo' : 2 * (b.drop : ℤ) + (b.rise : ℤ) + (ε : ℤ) ≤ (b.high : ℤ) := by
        exact_mod_cast htwo_drop
      omega
    have hi''_le_D : ℓ x' - (y - (b.drop : ℤ)) ≤ (b.depth : ℤ) := by
      have hhigh' : (b.high : ℤ) ≤ (b.depth : ℤ) := by exact_mod_cast hhigh_le
      omega
    -- Step 4: retraction onto the block, read from the position of least label.
    let c' : ℕ → V := fun p => c ((m + p) % N)
    let a' : ℕ := b.start + N - m
    have hrot : IsLabelledContour c' N ℓ := h.rotate hN m
    have hGrot : IsCyclicCornerGraph c' N ℓ G :=
      (isCyclicCornerGraph_rotate_iff h hN m).2 hG
    have hc'0 : c' 0 = c m := by
      dsimp [c']
      exact c_mod_le h hm
    have hmin' : ∀ v, ℓ (c' 0) ≤ ℓ v := by
      rw [hc'0]
      exact hmin
    have hblock_same : ∀ p ≤ b.length, c' (a' + p) = c (b.start + p) := by
      intro p hp
      dsimp [c', a']
      rw [rotate_block_eq hm (by omega)]
    have ha'add : a' + b.length ≤ N := by
      dsimp [a']
      omega
    have ha'eq : c' a' = c' (a' + b.length) := by
      have h0 : c' a' = c b.start := by
        simpa using hblock_same 0 (Nat.zero_le _)
      have hM : c' (a' + b.length) = c (b.start + b.length) :=
        hblock_same b.length le_rfl
      rw [h0, hM]
      exact hstart_eq
    have hc'a' : c' a' = c b.start := by
      simpa using hblock_same 0 (Nat.zero_le _)
    have hseg : IsLabelledContour (contourSegment c b.start b.length) b.length
        (ℓ ∘ Subtype.val) :=
      h.isLabelledContour_contourSegment hMN hstart_eq
    have hsegrot : IsLabelledContour (contourSegment c' a' b.length) b.length
        (ℓ ∘ Subtype.val) :=
      hrot.isLabelledContour_contourSegment ha'add ha'eq
    have hSS : IsSameContour (contourSegment c b.start b.length) (ℓ ∘ Subtype.val)
        (contourSegment c' a' b.length) (ℓ ∘ Subtype.val) b.length 0 :=
      isSameContour_contourSegment ℓ hblock_same
    have htraversal_rot : IsRightTraversal (contourSegment c' a' b.length) b.length
        (ℓ ∘ Subtype.val) b.depth b.low b.high δ :=
      (hSS.isRightTraversal_iff hseg hsegrot).2 hb.isRightTraversal

    let ω' : G.Walk (some w') (some (c j)) :=
      (Γ.drop (i₁ + 1)).copy (by simpa [w'] using hv (i₁ + 1)) rfl
    have hω'len : ω'.length = ω.length - i₁ := by
      dsimp [ω']
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, hΓlen]
      omega
    have hdist_x'cj : G.dist (some x') (some (c j)) = ω.length + 1 - i₁ := by
      have hx'get : Γ.getVert i₁ = some x' := by simpa [x'] using hv i₁
      have hgeod := dist_getVert_eq_of_geodesic hconn Γ hΓdist hi₁_le
      rw [hx'get] at hgeod
      rw [hgeod.1, hΓlen]
    have hω'_prop : ∀ u ∈ ω'.support, ∃ v, u = some v ∧
        ∀ p q, p ≤ a' → a' + b.length ≤ q → q ≤ N →
          c' p = v → c' q = v → v = c' a' := by
      intro u hu
      obtain ⟨k, hkget, hkle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
      have hget : ω'.getVert k = Γ.getVert (i₁ + 1 + k) := by
        dsimp [ω']
        rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
      have huv : u = some (v (i₁ + 1 + k)) := by
        rw [← hkget, hget, hv]
      have hk_l := hkle
      rw [hω'len] at hk_l
      have hidx_le : i₁ + 1 + k ≤ ω.length + 1 := by omega
      have hidx_gt : i₁ < i₁ + 1 + k := by omega
      have hnotlate := hnotlate_after (i₁ + 1 + k) hidx_gt hidx_le
      refine ⟨v (i₁ + 1 + k), huv, ?_⟩
      intro p q hp hq_ge hqN hcp hcq
      exfalso
      have hNle : N ≤ m + q := by dsimp [a'] at hq_ge; omega
      have hq0_ge : b.start + b.length ≤ m + q - N := by dsimp [a'] at hq_ge; omega
      have hq0_le : m + q - N ≤ m := by omega
      have hmod : (m + q) % N = (m + q - N) % N := Nat.mod_eq_sub_mod hNle
      have hc1 : c ((m + q) % N) = c ((m + q - N) % N) := congrArg c hmod
      have hc2 : c ((m + q - N) % N) = c (m + q - N) :=
        c_mod_le h (le_trans hq0_le hm)
      have hc'q : c ((m + q) % N) = v (i₁ + 1 + k) := hcq
      have hcq0 : c (m + q - N) = v (i₁ + 1 + k) :=
        (hc1.trans hc2).symm.trans hc'q
      exact hnotlate ⟨m + q - N, hq0_ge, hq0_le, hcq0⟩
    have hretract_le := hrot.dist_segmentRetract_le hGrot hmin' ha'add ha'eq ω' hω'_prop
    let i₀ : ℕ := ((b.drop : ℤ) + (y' - y)).toNat
    have hi₀_nonneg : 0 ≤ (b.drop : ℤ) + (y' - y) := by
      have hAε : (ε : ℤ) ≤ b.drop := by
        have h := hdrop_ge
        have hQ : (0 : ℤ) ≤ b.low := Int.natCast_nonneg _
        omega
      omega
    have hi₀_cast : (i₀ : ℤ) = b.drop + (y' - y) :=
      Int.toNat_of_nonneg hi₀_nonneg
    have hi₀_ge_Q : b.low ≤ i₀ := by
      have : (b.low : ℤ) ≤ (i₀ : ℤ) := by
        rw [hi₀_cast]
        omega
      exact_mod_cast this
    have hi₀_le_B : i₀ ≤ b.high := by
      have : (i₀ : ℤ) ≤ (b.high : ℤ) := by
        rw [hi₀_cast]
        omega
      exact_mod_cast this
    have hi₀_le_D : i₀ ≤ b.depth := le_trans hi₀_le_B hhigh_le

    have hΦcj : segmentRetract c' ℓ a' b.length (c j) =
        cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
          (b.depth - i₀) := by
      let tj : ℕ := j + N - m
      have htj_lt_N : tj < N := by dsimp [tj]; omega
      have htj_le_N : tj ≤ N := le_of_lt htj_lt_N
      have htj_c : c' tj = c j := by
        dsimp [c', tj]
        rw [rotate_pos_eq hm (by omega)]
      have htj_label : ℓ (c' tj) =
          ℓ (c' a') - ((b.depth - i₀ : ℕ) : ℤ) := by
        rw [htj_c, hc'a', hlabel_start_eq, hj1]
        have hcastsub : ((b.depth - i₀ : ℕ) : ℤ) = (b.depth : ℤ) - (i₀ : ℤ) :=
          Nat.cast_sub hi₀_le_D
        rw [hcastsub, hi₀_cast]
        omega
      by_cases hja : j ≤ b.start
      · have hno_rot : ∀ p q, p ≤ a' → a' + b.length ≤ q → q ≤ N →
            c' p = c j → c' q = c j → c j = c' a' := by
          intro p q hp hq_ge hqN hcp hcq
          exfalso
          have hNle : N ≤ m + q := by dsimp [a'] at hq_ge; omega
          have hq0_ge : b.start + b.length ≤ m + q - N := by dsimp [a'] at hq_ge; omega
          have hq0_le : m + q - N ≤ m := by omega
          have hmod : (m + q) % N = (m + q - N) % N := Nat.mod_eq_sub_mod hNle
          have hc1 : c ((m + q) % N) = c ((m + q - N) % N) := congrArg c hmod
          have hc2 : c ((m + q - N) % N) = c (m + q - N) :=
            c_mod_le h (le_trans hq0_le hm)
          have hcq0 : c (m + q - N) = c j :=
            (hc1.trans hc2).symm.trans hcq
          have hlp : late (ω.length + 1) := by
            refine ⟨m + q - N, hq0_ge, hq0_le, ?_⟩
            rw [hvn]
            exact hcq0
          exact hnotlate_n hlp
        have htja : tj ≤ a' := by dsimp [a', tj]; omega
        have hleft := segmentRetract_left hrot ha'add ha'eq hno_rot htja htj_c
        rw [hleft]
        have hdiff : ℓ (c' a') - ℓ (c j) = ((b.depth - i₀ : ℕ) : ℤ) := by
          have h := htj_label
          rw [htj_c] at h
          omega
        rw [hdiff, Int.toNat_natCast]
      · have hja' : b.start < j := lt_of_not_ge hja
        have hpjM : j - b.start ≤ b.length := by omega
        have hc'_inside : c' (a' + (j - b.start)) = c j := by
          have h := hblock_same (j - b.start) hpjM
          rwa [show b.start + (j - b.start) = j by omega] at h
        have hinside := segmentRetract_inside c' ℓ a' b.length (j - b.start) hpjM
        rw [hc'_inside] at hinside
        have hhat : a' ≤ tj := by dsimp [a', tj]; omega
        have hht : tj ≤ a' + b.length := by dsimp [a', tj]; omega
        have hlt_tj : ∀ p, a' ≤ p → p < tj → ℓ (c' tj) < ℓ (c' p) := by
          intro p hpa' hptj
          have hq : p - a' ≤ b.length := by dsimp [a', tj] at hpa' hptj ⊢; omega
          have hc'p : c' p = c (b.start + (p - a')) := by
            have h := hblock_same (p - a') hq
            rwa [show a' + (p - a') = p by omega] at h
          have hk_lt_j : b.start + (p - a') < j := by dsimp [a', tj] at hpa' hptj; omega
          have hlabel := hj2 (b.start + (p - a')) hk_lt_j
          rw [htj_c, hc'p, hj1]
          exact hlabel
        have hcut := cutLeft_contourSegment_eq_segmentPoint (c := c') (ℓ := ℓ)
          (a := a') (M := b.length) (t := tj) (r := b.depth - i₀)
          hhat hht hlt_tj htj_label
        have hsp : segmentPoint c' ℓ a' b.length tj =
            .inl (contourSegment c' a' b.length (tj - a')) := by
          simp [segmentPoint, hht]
        have hsub : tj - a' = j - b.start := by dsimp [a', tj]; omega
        rw [hcut, hsp, hsub]
        exact hinside

    let i'' : ℤ := ℓ x' - (y - (b.drop : ℤ))
    have hi''_nonneg_r : 0 ≤ (b.depth : ℤ) - i'' := by
      dsimp [i'']
      omega
    let r : ℕ := ((b.depth : ℤ) - i'').toNat
    have hr_cast : (r : ℤ) = (b.depth : ℤ) - i'' :=
      Int.toNat_of_nonneg hi''_nonneg_r
    have hdist_one : (cutGraph (contourSegment c' a' b.length) b.length
        (ℓ ∘ Subtype.val)).dist (segmentRetract c' ℓ a' b.length w')
        (cutRight (contourSegment c' a' b.length) b.length r) ≤ 1 := by
      by_cases hvisit : ∃ q₁, b.start ≤ q₁ ∧ q₁ < b.start + b.length ∧ c q₁ = w'
      · have hchoose : ∃ q₁, b.start ≤ q₁ ∧ q₁ < b.start + b.length ∧
            c q₁ = w' ∧ q' ≤ q₁ := by
          by_cases hq'ge : b.start ≤ q'
          · exact ⟨q', hq'ge, hq'_lt_am, hq'c, le_rfl⟩
          · obtain ⟨q₁, hq₁a, hq₁lt, hq₁c⟩ := hvisit
            exact ⟨q₁, hq₁a, hq₁lt, hq₁c, by omega⟩
        obtain ⟨q₁, hq₁a, hq₁lt, hq₁c, hq₁ge_q'⟩ := hchoose
        let t₁ : ℕ := q₁ + N - m
        have hq₁_ltN : q₁ < N := by omega
        have ht₁_ltN : t₁ < N := by dsimp [t₁]; omega
        have ht₁_c : c' t₁ = w' := by
          dsimp [c', t₁]
          rw [rotate_pos_eq hm hq₁_ltN]
          exact hq₁c
        have ht₁_ge_a' : a' ≤ t₁ := by dsimp [a', t₁]; omega
        have ht₁_le_M : t₁ ≤ a' + b.length := by dsimp [a', t₁]; omega
        have hinside_w : segmentRetract c' ℓ a' b.length w' =
            .inl (contourSegment c' a' b.length (t₁ - a')) := by
          have hEq : c' (a' + (t₁ - a')) = w' := by
            rw [show a' + (t₁ - a') = t₁ by omega]
            exact ht₁_c
          rw [← hEq]
          exact segmentRetract_inside c' ℓ a' b.length (t₁ - a') (by omega)
        have hlabel_am : ℓ w' ≤ ℓ (c b.start) := by
          have h := hlab_bound (b.start + b.length) (le_of_lt hq'_lt_am) hp'_gt_am
          rwa [← hstart_eq] at h
        rw [hlabel_start_eq] at hlabel_am
        have hrc := hr_cast
        dsimp [i''] at hrc
        have hwl : ℓ w' = ℓ x' + 1 := by omega
        have hr_pos : 1 ≤ r := by omega
        have hr_minus_one : ℓ (c' a') - ℓ w' = ((r - 1 : ℕ) : ℤ) := by
          have hcastsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 :=
            Nat.cast_sub hr_pos
          rw [hcastsub, hrc, hc'a', hlabel_start_eq]
          omega
        have hlabel_j : (ℓ ∘ Subtype.val)
              (contourSegment c' a' b.length (t₁ - a')) =
            (ℓ ∘ Subtype.val) (contourSegment c' a' b.length 0) -
              ((r - 1 : ℕ) : ℤ) := by
          simp only [Function.comp_apply]
          rw [coe_contourSegment c' a' (by omega : t₁ - a' ≤ b.length),
            coe_contourSegment c' a' (Nat.zero_le _)]
          have h1 : a' + (t₁ - a') = t₁ := by omega
          rw [h1, Nat.add_zero, ht₁_c]
          omega
        have hmono : ∀ k, t₁ - a' ≤ k → k ≤ b.length →
            (ℓ ∘ Subtype.val) (contourSegment c' a' b.length (t₁ - a')) ≤
              (ℓ ∘ Subtype.val) (contourSegment c' a' b.length k) := by
          intro k hk1 hk2
          simp only [Function.comp_apply]
          rw [coe_contourSegment c' a' (by omega : t₁ - a' ≤ b.length),
            coe_contourSegment c' a' hk2]
          have h1 : a' + (t₁ - a') = t₁ := by omega
          rw [h1, ht₁_c]
          have hk_orig : q₁ ≤ b.start + k := by dsimp [a', t₁] at hk1; omega
          have hk_lt_p' : b.start + k < p' := by omega
          have hle := hlab_bound (b.start + k) (by omega) hk_lt_p'
          rw [hblock_same k hk2]
          exact hle
        have hcutadj := hsegrot.adj_cutRight (j := t₁ - a') (r := r - 1)
          (by omega) hlabel_j hmono
        have hsucc_r : (r - 1) + 1 = r := by omega
        rw [hsucc_r] at hcutadj
        rw [hinside_w, SimpleGraph.dist_eq_one_iff_adj.mpr hcutadj]
      · have hq'_lt_a : q' < b.start := by
          by_contra hnot
          have ha_le : b.start ≤ q' := le_of_not_gt hnot
          exact hvisit ⟨q', ha_le, hq'_lt_am, hq'c⟩
        have hblock_all_w : ∀ k ≤ b.length, ℓ w' ≤ ℓ (c (b.start + k)) := by
          intro k hk
          have hq'_le : q' ≤ b.start + k := by omega
          have hk_lt_p' : b.start + k < p' := by
            have : b.start + k ≤ b.start + b.length := by omega
            omega
          exact hlab_bound (b.start + k) hq'_le hk_lt_p'
        have hlabel_a : ℓ w' ≤ ℓ (c b.start) := by
          have h := hblock_all_w 0 (Nat.zero_le _)
          simpa using h
        rw [hlabel_start_eq] at hlabel_a
        have hrc := hr_cast
        dsimp [i''] at hrc
        have hwl : ℓ w' = ℓ x' + 1 := by omega
        have hr_pos : 1 ≤ r := by omega
        have hr_minus_one : ℓ (c' a') - ℓ w' = ((r - 1 : ℕ) : ℤ) := by
          have hcastsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub hr_pos
          rw [hcastsub, hrc, hc'a', hlabel_start_eq]
          omega
        let tq : ℕ := q' + N - m
        have htq_le_a' : tq ≤ a' := by dsimp [a', tq]; omega
        have htq_c : c' tq = w' := by
          dsimp [c', tq]
          rw [rotate_pos_eq hm (by omega)]
          exact hq'c
        have hno_rot : ∀ p q, p ≤ a' → a' + b.length ≤ q → q ≤ N →
            c' p = w' → c' q = w' → w' = c' a' := by
          intro p q hp hq_ge hqN hcp hcq
          exfalso
          have hNle : N ≤ m + q := by dsimp [a'] at hq_ge; omega
          have hq0_ge : b.start + b.length ≤ m + q - N := by dsimp [a'] at hq_ge; omega
          have hq0_le : m + q - N ≤ m := by omega
          have hmod : (m + q) % N = (m + q - N) % N := Nat.mod_eq_sub_mod hNle
          have hc1 : c ((m + q) % N) = c ((m + q - N) % N) := congrArg c hmod
          have hc2 : c ((m + q - N) % N) = c (m + q - N) :=
            c_mod_le h (le_trans hq0_le hm)
          have hcq0 : c (m + q - N) = w' :=
            (hc1.trans hc2).symm.trans hcq
          have hvis := hw'_visits (m + q - N) (le_trans hq0_le hm) hcq0
          omega
        have hΦw_left : segmentRetract c' ℓ a' b.length w' =
            cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
              (r - 1) := by
          rw [segmentRetract_left hrot ha'add ha'eq hno_rot htq_le_a' htq_c]
          have hrm : (ℓ (c' a') - ℓ w').toNat = r - 1 := by
            rw [hr_minus_one, Int.toNat_natCast]
          rw [hrm]
        have hi''_neg : i'' < 0 := by
          have hp₀k : p₀ - b.start ≤ b.length := by omega
          have hle := hblock_all_w (p₀ - b.start) hp₀k
          have hp₀eq : b.start + (p₀ - b.start) = p₀ := by omega
          rw [hp₀eq, hp₀label] at hle
          dsimp [i'']
          omega
        have hcut_eq_r : cutLeft (contourSegment c' a' b.length) b.length
              (ℓ ∘ Subtype.val) r =
            cutRight (contourSegment c' a' b.length) b.length r := by
          apply hsegrot.cutLeft_eq_cutRight
          intro v
          obtain ⟨k, hkM, hkv⟩ := v.2
          have hroot_sub : (ℓ ∘ Subtype.val) (contourSegment c' a' b.length 0) -
              (r : ℤ) = ℓ x' := by
            change ℓ ((contourSegment c' a' b.length 0 :
              {v // ∃ q ≤ b.length, c' (a' + q) = v}) : V) - (r : ℤ) = ℓ x'
            have hs0 : ((contourSegment c' a' b.length 0 :
              {v // ∃ q ≤ b.length, c' (a' + q) = v}) : V) = c' a' := by
              rw [coe_contourSegment c' a' (Nat.zero_le _)]
              simp
            rw [hs0, hc'a', hlabel_start_eq]
            have hrc2 := hr_cast
            dsimp [i''] at hrc2
            omega
          rw [hroot_sub]
          have hvlabel : (ℓ ∘ Subtype.val) v = ℓ (c (b.start + k)) := by
            change ℓ (v : V) = _
            rw [← hkv, hblock_same k hkM]
          rw [hvlabel]
          have hble := hblock_labels k hkM
          dsimp [i''] at hi''_neg
          omega
        have hdist_cut : ((cutGraph (contourSegment c' a' b.length) b.length
              (ℓ ∘ Subtype.val)).dist
              (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val) (r - 1))
              (cutRight (contourSegment c' a' b.length) b.length r) : ℤ) = 1 := by
          rw [← hcut_eq_r]
          rw [hsegrot.dist_cutLeft]
          have hcastsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub hr_pos
          rw [hcastsub]
          have : (r : ℤ) - 1 - (r : ℤ) = -1 := by omega
          rw [this, abs_neg, abs_one]
        have hdist_nat : (cutGraph (contourSegment c' a' b.length) b.length
              (ℓ ∘ Subtype.val)).dist
              (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val) (r - 1))
              (cutRight (contourSegment c' a' b.length) b.length r) = 1 := by
          exact_mod_cast hdist_cut
        rw [hΦw_left, hdist_nat]
    have hD_i₀_ub : ((cutGraph (contourSegment c' a' b.length) b.length
          (ℓ ∘ Subtype.val)).dist
          (cutRight (contourSegment c' a' b.length) b.length r)
          (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
            (b.depth - i₀)) : ℕ) ≤ G.dist (some x') (some (c j)) := by
      have htri := hsegrot.connected_cutGraph.dist_triangle
        (u := cutRight (contourSegment c' a' b.length) b.length r)
        (v := segmentRetract c' ℓ a' b.length w')
        (w := segmentRetract c' ℓ a' b.length (c j))
      rw [hΦcj] at htri
      have hretract_le' := hretract_le
      rw [hΦcj] at hretract_le'
      have h1 : (cutGraph (contourSegment c' a' b.length) b.length
            (ℓ ∘ Subtype.val)).dist
            (cutRight (contourSegment c' a' b.length) b.length r)
            (segmentRetract c' ℓ a' b.length w') ≤ 1 := by
        rw [SimpleGraph.dist_comm]
        exact hdist_one
      have hω'len' : ω'.length = G.dist (some x') (some (c j)) - 1 := by
        rw [hω'len, hdist_x'cj]
        omega
      have h2 : (cutGraph (contourSegment c' a' b.length) b.length
            (ℓ ∘ Subtype.val)).dist
            (segmentRetract c' ℓ a' b.length w')
            (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
              (b.depth - i₀)) ≤
          G.dist (some x') (some (c j)) - 1 := by
        exact le_trans hretract_le' (le_of_eq hω'len')
      have hpos : 0 < G.dist (some x') (some (c j)) := by
        rw [hdist_x'cj]
        omega
      calc (cutGraph (contourSegment c' a' b.length) b.length
              (ℓ ∘ Subtype.val)).dist
              (cutRight (contourSegment c' a' b.length) b.length r)
              (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
                (b.depth - i₀))
          ≤ (cutGraph (contourSegment c' a' b.length) b.length
              (ℓ ∘ Subtype.val)).dist
              (cutRight (contourSegment c' a' b.length) b.length r)
              (segmentRetract c' ℓ a' b.length w') +
            (cutGraph (contourSegment c' a' b.length) b.length
              (ℓ ∘ Subtype.val)).dist
              (segmentRetract c' ℓ a' b.length w')
              (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
                (b.depth - i₀)) := htri
        _ ≤ 1 + (G.dist (some x') (some (c j)) - 1) := Nat.add_le_add h1 h2
        _ = G.dist (some x') (some (c j)) := by omega
    -- Step 5: traversal along the left boundary of the rotated block.
    have htraversal_ineq :
        ((cutGraph (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)).dist
            (cutRight (contourSegment c' a' b.length) b.length r)
            (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
              (b.depth - b.low)) : ℤ) +
          ((i₀ : ℤ) - (b.low : ℤ)) ≤
        ((cutGraph (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)).dist
            (cutRight (contourSegment c' a' b.length) b.length r)
            (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
              (b.depth - i₀)) : ℤ) + (δ : ℤ) := by
      by_cases hi''nonneg : 0 ≤ i''
      · let i''Nat : ℕ := i''.toNat
        have hi''Nat_cast : (i''Nat : ℤ) = i'' := Int.toNat_of_nonneg hi''nonneg
        have hi''Nat_le_B : i''Nat ≤ b.high := by
          have h : (i''Nat : ℤ) ≤ (b.high : ℤ) := by
            rw [hi''Nat_cast]
            exact hi''_le_B
          exact_mod_cast h
        have hi''Nat_le_D : i''Nat ≤ b.depth := le_trans hi''Nat_le_B hhigh_le
        have hDsub_r : b.depth - i''Nat = r := by
          have hcast : ((b.depth - i''Nat : ℕ) : ℤ) = (r : ℤ) := by
            rw [Nat.cast_sub hi''Nat_le_D, hr_cast, hi''Nat_cast]
          exact_mod_cast hcast
        have htr := htraversal_rot i''Nat hi''Nat_le_B i₀ hi₀_ge_Q hi₀_le_B
        rw [hDsub_r] at htr
        have htr_int :
            ((cutGraph (contourSegment c' a' b.length) b.length
                (ℓ ∘ Subtype.val)).dist
                (cutRight (contourSegment c' a' b.length) b.length r)
                (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
                  (b.depth - b.low)) : ℤ) + ((i₀ - b.low : ℕ) : ℤ) ≤
            ((cutGraph (contourSegment c' a' b.length) b.length
                (ℓ ∘ Subtype.val)).dist
                (cutRight (contourSegment c' a' b.length) b.length r)
                (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
                  (b.depth - i₀)) : ℤ) + (δ : ℤ) := by
          exact_mod_cast htr
        have hQcast : ((i₀ - b.low : ℕ) : ℤ) = (i₀ : ℤ) - (b.low : ℤ) :=
          Nat.cast_sub hi₀_ge_Q
        rwa [hQcast] at htr_int
      · have hi''_lt0 : i'' < 0 := lt_of_not_ge hi''nonneg
        have hr_gt_D : b.depth < r := by
          have hrc := hr_cast
          have h : (b.depth : ℤ) < (r : ℤ) := by omega
          exact_mod_cast h
        have hr_pos : 1 ≤ r := by omega
        have hcut_eq_r :
            cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val) r =
              cutRight (contourSegment c' a' b.length) b.length r := by
          apply hsegrot.cutLeft_eq_cutRight
          intro v
          obtain ⟨k, hkM, hkv⟩ := v.2
          have hroot_sub :
              (ℓ ∘ Subtype.val) (contourSegment c' a' b.length 0) - (r : ℤ) = ℓ x' := by
            change ℓ ((contourSegment c' a' b.length 0 :
              {v // ∃ q ≤ b.length, c' (a' + q) = v}) : V) - (r : ℤ) = ℓ x'
            have hs0 : ((contourSegment c' a' b.length 0 :
              {v // ∃ q ≤ b.length, c' (a' + q) = v}) : V) = c' a' := by
              rw [coe_contourSegment c' a' (Nat.zero_le _)]
              simp
            rw [hs0, hc'a', hlabel_start_eq]
            have hrc2 := hr_cast
            dsimp [i''] at hrc2
            omega
          rw [hroot_sub]
          have hvlabel : (ℓ ∘ Subtype.val) v = ℓ (c (b.start + k)) := by
            change ℓ (v : V) = _
            rw [← hkv, hblock_same k hkM]
          rw [hvlabel]
          have hble := hblock_labels k hkM
          dsimp [i''] at hi''_lt0
          omega
        have hdistQ_cast :
            ((cutGraph (contourSegment c' a' b.length) b.length
                (ℓ ∘ Subtype.val)).dist
                (cutRight (contourSegment c' a' b.length) b.length r)
                (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
                  (b.depth - b.low)) : ℤ) =
              (r : ℤ) - ((b.depth - b.low : ℕ) : ℤ) := by
          rw [← hcut_eq_r, hsegrot.dist_cutLeft]
          have hnonneg : (0 : ℤ) ≤ (r : ℤ) - ((b.depth - b.low : ℕ) : ℤ) := by
            have hle : (b.depth - b.low : ℕ) ≤ r := by omega
            have hle' : ((b.depth - b.low : ℕ) : ℤ) ≤ (r : ℤ) := by exact_mod_cast hle
            omega
          rw [abs_of_nonneg hnonneg]
        have hdistI_cast :
            ((cutGraph (contourSegment c' a' b.length) b.length
                (ℓ ∘ Subtype.val)).dist
                (cutRight (contourSegment c' a' b.length) b.length r)
                (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
                  (b.depth - i₀)) : ℤ) =
              (r : ℤ) - ((b.depth - i₀ : ℕ) : ℤ) := by
          rw [← hcut_eq_r, hsegrot.dist_cutLeft]
          have hnonneg : (0 : ℤ) ≤ (r : ℤ) - ((b.depth - i₀ : ℕ) : ℤ) := by
            have hle : (b.depth - i₀ : ℕ) ≤ r := by omega
            have hle' : ((b.depth - i₀ : ℕ) : ℤ) ≤ (r : ℤ) := by exact_mod_cast hle
            omega
          rw [abs_of_nonneg hnonneg]
        rw [hdistQ_cast, hdistI_cast]
        have hQcast : ((b.depth - b.low : ℕ) : ℤ) =
            (b.depth : ℤ) - (b.low : ℤ) :=
          Nat.cast_sub (le_trans hi₀_ge_Q hi₀_le_D)
        have hIcast : ((b.depth - i₀ : ℕ) : ℤ) =
            (b.depth : ℤ) - (i₀ : ℤ) := Nat.cast_sub hi₀_le_D
        rw [hQcast, hIcast]
        have hδnonneg : (0 : ℤ) ≤ (δ : ℤ) := Int.natCast_nonneg _
        omega

    -- Step 6: projection of the block onto the whole graph.
    let K : ℤ := y - (b.drop : ℤ) + (b.low : ℤ)
    have hstartK : K ≤ ℓ (c b.start) := by
      rw [hlabel_start_eq]
      have hQD : b.low ≤ b.depth := le_trans hi₀_ge_Q hi₀_le_D
      have hQD' : (b.low : ℤ) ≤ (b.depth : ℤ) := by exact_mod_cast hQD
      dsimp [K]
      omega
    have hexK : ∃ q ≤ b.length, ℓ (c (b.start + q)) ≤ K := by
      refine ⟨p₀ - b.start, by omega, ?_⟩
      have hp₀eq : b.start + (p₀ - b.start) = p₀ := by omega
      rw [hp₀eq, hp₀label]
      dsimp [K]
      have hQ0 : (0 : ℤ) ≤ b.low := Int.natCast_nonneg _
      omega
    obtain ⟨t', ht'a, ht'le, ht'label, ht'firstblock⟩ :=
      exists_first_label_in_block h hMN hstartK hexK
    have ht'first : ∀ p, p < t' → K < ℓ (c p) := by
      intro p hpt
      by_cases hpa : p < b.start
      · by_cases hps : p < s
        · have hylt : y < ℓ (c p) := hs.2 p hps
          have hKy : K < y := by
            have hdl : (0 : ℤ) < (b.drop : ℤ) - (b.low : ℤ) := by
              have h := hdrop_ge
              have hQ : (0 : ℤ) ≤ b.low := Int.natCast_nonneg _
              omega
            dsimp [K]
            omega
          exact lt_trans hKy hylt
        · have hle_sp : s ≤ p := le_of_not_gt hps
          have hlt := hlt_label p hle_sp (le_of_lt hpa)
          simpa [K] using hlt
      · have hle_ap : b.start ≤ p := le_of_not_gt hpa
        have hlt := ht'firstblock p hle_ap hpt
        simpa [K] using hlt
    have ht'le_m : t' ≤ m := by omega
    have ht'N : t' ≤ N := le_trans ht'le_m hm
    have hsegtime_t' : IsSegmentTime c ℓ b.start b.length t' :=
      ⟨ht'a, Or.inl ht'le⟩
    have hs₁_le_t' : s₁ ≤ t' := by
      by_contra hnot
      have hlt : t' < s₁ := lt_of_not_ge hnot
      have hlt' : y - (ε : ℤ) < ℓ (c t') := hs₁.2 t' hlt
      have hKle : K ≤ y - (ε : ℤ) := by
        have hAεQ : (ε : ℤ) + (b.low : ℤ) ≤ (b.drop : ℤ) := by
          rw [add_comm]
          exact hdrop_ge
        dsimp [K]
        omega
      rw [ht'label] at hlt'
      omega
    have hs₁N : s₁ ≤ N := le_trans hs₁_le_t' ht'N
    have hs₁1 : ℓ (c s₁) = y - (ε : ℤ) := hs₁.1
    have hdist_s1_t' : (G.dist (some (c s₁)) (some (c t')) : ℤ) =
        (b.drop : ℤ) - (b.low : ℤ) - (ε : ℤ) := by
      have hlt_t' : ∀ p, s₁ ≤ p → p < t' → ℓ (c t') < ℓ (c p) := by
        intro p _ hp'
        have h := ht'first p hp'
        rwa [ht'label]
      have hd := IsCyclicCornerGraph.dist_eq_sub h hG hs₁_le_t' ht'N hlt_t'
      rw [hs₁1, ht'label] at hd
      dsimp [K] at hd
      omega
    have ht'_label_sub : ℓ (c t') =
        ℓ (c b.start) - ((b.depth - b.low : ℕ) : ℤ) := by
      rw [ht'label, hlabel_start_eq]
      have hsub : ((b.depth - b.low : ℕ) : ℤ) =
          (b.depth : ℤ) - (b.low : ℤ) :=
        Nat.cast_sub (le_trans hi₀_ge_Q hi₀_le_D)
      rw [hsub]
      dsimp [K]
      omega
    have hp'_label_r : ℓ (c p') = ℓ (c b.start) - (r : ℤ) := by
      rw [hp'c, hlabel_start_eq]
      have hrc := hr_cast
      dsimp [i''] at hrc
      omega
    have hlt_p' : ∀ p, b.start + b.length ≤ p → p < p' → ℓ (c p') < ℓ (c p) := by
      intro p hp hp'
      rcases hsegtime_p'.2 with hle | hlt
      · omega
      · exact hlt p hp hp'
    have hsp_p' : segmentPoint c ℓ b.start b.length p' =
        cutRight (contourSegment c b.start b.length) b.length r := by
      exact (cutRight_contourSegment_eq_segmentPoint hstart_eq (le_of_lt hp'_gt_am)
        hlt_p' hp'_label_r).symm
    have hsp_t' : segmentPoint c ℓ b.start b.length t' =
        cutLeft (contourSegment c b.start b.length) b.length (ℓ ∘ Subtype.val)
          (b.depth - b.low) := by
      have hlt_block : ∀ p, b.start ≤ p → p < t' → ℓ (c t') < ℓ (c p) := by
        intro p hp hp'
        have h := ht'firstblock p hp hp'
        rwa [ht'label]
      exact (cutLeft_contourSegment_eq_segmentPoint (c := c) (ℓ := ℓ)
        (a := b.start) (M := b.length) (t := t') (r := b.depth - b.low)
        ht'a ht'le hlt_block ht'_label_sub).symm
    have hM : b.start + b.length ≤ m := by omega
    have hproj := h.dist_le_dist_segmentPoint hN hG hm hM hstart_eq
      hsegtime_p' hp'_le_m hsegtime_t' ht'le_m
    have hsame := hSS.dist_cutRight_cutLeft hseg hsegrot r (b.depth - b.low)
    have hproj_ub : (G.dist (some x') (some (c t')) : ℤ) ≤
        ((cutGraph (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)).dist
          (cutRight (contourSegment c' a' b.length) b.length r)
          (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
            (b.depth - b.low)) : ℤ) := by
      rw [hsp_p', hsp_t', hp'c] at hproj
      rw [← hsame] at hproj
      exact_mod_cast hproj
    have hD_i₀_int :
        ((cutGraph (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)).dist
          (cutRight (contourSegment c' a' b.length) b.length r)
          (cutLeft (contourSegment c' a' b.length) b.length (ℓ ∘ Subtype.val)
            (b.depth - i₀)) : ℤ) ≤ (G.dist (some x') (some (c j)) : ℤ) := by
      exact_mod_cast hD_i₀_ub
    have hx't' : (G.dist (some x') (some (c t')) : ℤ) +
        ((i₀ : ℤ) - (b.low : ℤ)) ≤
        (G.dist (some x') (some (c j)) : ℤ) + (δ : ℤ) := by
      omega
    have htri_s₁ : (G.dist (some x') (some (c s₁)) : ℤ) ≤
        (G.dist (some x') (some (c t')) : ℤ) +
          (G.dist (some (c t')) (some (c s₁)) : ℤ) := by
      have htri := hconn.dist_triangle (u := some x') (v := some (c t')) (w := some (c s₁))
      exact_mod_cast htri
    have hts : G.dist (some (c t')) (some (c s₁)) =
        G.dist (some (c s₁)) (some (c t')) := SimpleGraph.dist_comm
    rw [hts, hdist_s1_t'] at htri_s₁
    have hx's1 : (G.dist (some x') (some (c s₁)) : ℤ) + (ε : ℤ) + (y' - y) ≤
        (G.dist (some x') (some (c j)) : ℤ) + (δ : ℤ) := by
      have hi₀c := hi₀_cast
      omega
    have hgeodΓ := dist_getVert_eq_of_geodesic hconn Γ hΓdist hi₁_le
    have hx'get : Γ.getVert i₁ = some x' := by simpa [x'] using hv i₁
    rw [hx'get] at hgeodΓ
    have hsum_x : (G.dist (some x) (some x') : ℤ) +
        (G.dist (some x') (some (c j)) : ℤ) =
        (G.dist (some x) (some (c j)) : ℤ) := by
      have h1 := hgeodΓ.1
      have h2 := hgeodΓ.2
      have hnat : G.dist (some x) (some x') + G.dist (some x') (some (c j)) =
          G.dist (some x) (some (c j)) := by
        rw [h2, h1, hΓdist]
        omega
      exact_mod_cast hnat
    have htri_x : (G.dist (some x) (some (c s₁)) : ℤ) ≤
        (G.dist (some x) (some x') : ℤ) +
          (G.dist (some x') (some (c s₁)) : ℤ) := by
      have htri := hconn.dist_triangle (u := some x) (v := some x') (w := some (c s₁))
      exact_mod_cast htri
    omega
  · rcases haround with ⟨r, hrq, hcr, hrright, hrleft⟩
    have hx'_visit_r : b.start + b.length < r := hx'_visits r (by omega) hcr
    omega

end BrownianMap

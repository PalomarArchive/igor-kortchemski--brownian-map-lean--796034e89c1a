/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Barrier
public import BrownianMap.Quadrangulations.CyclicDistance
public import BrownianMap.Quadrangulations.TraversalTransfer
public import BrownianMap.Quadrangulations.SegmentDistance

/-!
# Crossing a left barrier

We prove the distance estimate for a geodesic crossing a left barrier of a labelled contour: the
way to the first position of a nearby label is, up to `δ`, at least as long as the way through
the first position of the label `y - ε`.
-/

@[expose] public section

namespace BrownianMap

variable {V : Type*} {c : ℕ → V} {N m : ℕ} {ℓ : V → ℤ}
  {G : SimpleGraph (Option V)} {y : ℤ} {ε δ : ℕ}

private lemma c_mod_of_le (h : IsLabelledContour c N ℓ) {q : ℕ} (hq : q ≤ N) :
    c (q % N) = c q := by
  rcases lt_or_eq_of_le hq with hlt | rfl
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [Nat.mod_self]
    exact h.last.symm

private lemma exists_some_getVert {H : SimpleGraph (Option V)} {u v : Option V}
    (ω : H.Walk u v) (hnone : none ∉ ω.support) (i : ℕ) :
    ∃ w : V, ω.getVert i = some w := by
  have hmem : ω.getVert i ∈ ω.support := SimpleGraph.Walk.getVert_mem_support ω i
  cases h : ω.getVert i with
  | none => exact False.elim (hnone (h ▸ hmem))
  | some w => exact ⟨w, rfl⟩

private lemma abs_sub_le_one {a b : ℤ} (h : |a - b| ≤ 1) : a ≤ b + 1 ∧ b ≤ a + 1 := by
  have h1 := neg_le_abs (a - b)
  have h2 := le_abs_self (a - b)
  constructor <;> omega

/-- Discrete intermediate value property for the labels of a labelled contour. -/
private lemma exists_label_between (h : IsLabelledContour c N ℓ) {p q : ℕ} {z : ℤ}
    (hpq : p ≤ q) (hqN : q ≤ N) (hp : z ≤ ℓ (c p)) (hq : ℓ (c q) ≤ z) :
    ∃ r, p ≤ r ∧ r ≤ q ∧ ℓ (c r) = z := by
  have aux : ∀ d p q : ℕ, q - p = d → p ≤ q → q ≤ N → z ≤ ℓ (c p) →
      ℓ (c q) ≤ z → ∃ r, p ≤ r ∧ r ≤ q ∧ ℓ (c r) = z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p q hd hpq hqN hpz hqz
      by_cases hz : ℓ (c p) = z
      · exact ⟨p, le_rfl, hpq, hz⟩
      have hzp : z < ℓ (c p) := lt_of_le_of_ne hpz (Ne.symm hz)
      have hpq' : p < q := by
        rcases lt_or_eq_of_le hpq with hlt | heq
        · exact hlt
        · exfalso; subst heq; exact hz (le_antisymm hqz hpz)
      have hstep := abs_sub_le_one (h.abs_sub_le p (by omega : p < N))
      have hp1 : z ≤ ℓ (c (p + 1)) := by
        omega
      obtain ⟨r, hr, hrq, hzr⟩ :=
        ih (q - (p + 1)) (by omega) (p + 1) q rfl (by omega) hqN hp1 hqz
      exact ⟨r, by omega, hrq, hzr⟩
  exact aux (q - p) p q rfl hpq hqN hp hq

/-- A walk that is geodesic, and a subwalk, give the distance between two of its vertices. -/
private lemma dist_getVert_eq_of_subwalk {α : Type*} {H : SimpleGraph α}
    {u v u' v' : α} (ω : H.Walk u v) (P : H.Walk u' v')
    (hP : P.length = H.dist u' v') (hsub : ω.IsSubwalk P)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ ω.length) :
    H.dist (ω.getVert i) (ω.getVert j) = j - i := by
  let p := (ω.drop i).take (j - i)
  have hplen : p.length = j - i := by
    simp only [p, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
    omega
  have hpsub : p.IsSubwalk P := by
    exact ((SimpleGraph.Walk.isSubwalk_take _ _).trans
      (SimpleGraph.Walk.isSubwalk_drop _ _)).trans hsub
  have hd := SimpleGraph.length_eq_dist_of_subwalk hP hpsub
  rw [hplen] at hd
  simpa [p, SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.drop_getVert,
    Nat.add_sub_cancel' hij, hij] using hd.symm

-- Simplifying the barrier conditions and distance bounds takes many heartbeats.
set_option maxHeartbeats 400000 in
/-- **Crossing a left barrier.** Let `j` be the first position of a label `y'` with `|y' - y| < ε`,
such that all visits of `c j` are before `m`. Let a geodesic go from `z`, which has a visit outside
the part of the contour of the barrier, to `c j`. Suppose that its last edge is drawn from a corner
after all the visits of `c j`, and that before this edge it avoids the extra vertex, the vertices
visited after `s₀` and the first vertices of all labels. Then, with `s₁` the first position of the
label `y - ε`, the distance from `z` to `c s₁` plus `ε + (y' - y)` is at most the distance from `z`
to `c j` plus `δ`. -/
theorem IsLabelledContour.dist_add_le_of_isLeftBarrier
    (h : IsLabelledContour c N ℓ) (hN : 0 < N) (hG : IsCyclicCornerGraph c N ℓ G)
    (hm : m ≤ N) (hmin : ∀ v, ℓ (c m) ≤ ℓ v)
    {s₀ s s₁ j : ℕ} {y' : ℤ} {b : BarrierData}
    (hs : IsLastPosition (fun p => ℓ (c p)) N y s)
    (hs₁ : IsFirstPosition (fun p => ℓ (c p)) (y - ε) s₁)
    (hj : IsFirstPosition (fun p => ℓ (c p)) y' j) (hy : |y' - y| < ε)
    (hb : IsLeftBarrier c N ℓ y ε δ s₀ s m b)
    (hjm : ∀ p ≤ N, c p = c j → p < m) {z x : V}
    (ω : G.Walk (some z) (some x)) (hω : (ω.length : ℤ) + 1 = G.dist (some z) (some (c j)))
    (hnone : none ∉ ω.support)
    (hz : ∃ p ≤ N, c p = z ∧ ¬ (b.left < p ∧ p < b.right))
    (hu : ∀ v, some v ∈ ω.support → ∀ p ≤ N, c p = v → p ≤ s₀)
    (hfirst : ∀ v, some v ∈ ω.support → ∀ p, (∀ p' < p, ℓ (c p) < ℓ (c p')) → c p ≠ v)
    (hedge : ∃ p ≤ N, (∀ p' ≤ N, c p' = c j → p' < p) ∧ c p = x ∧
      IsCyclicTarget c N ℓ p (some (c j))) :
    (G.dist (some z) (some (c s₁)) : ℤ) + ε + (y' - y) ≤
      G.dist (some z) (some (c j)) + δ := by
  classical
  set A : ℕ := b.drop with hA
  set Q : ℕ := b.low with hQ
  set B : ℕ := b.high with hB
  set Vr : ℕ := b.rise with hVr
  set D : ℕ := b.depth with hD
  set a : ℕ := b.start with ha
  set M : ℕ := b.length with hM
  set k' : ℕ := b.left with hk'
  set k : ℕ := b.right with hk
  let L : ℕ → ℤ := fun p => ℓ (c p)
  -- Basic interval facts.
  have hmk' : m ≤ k' := hb.le_left
  have hk'a : k' < a := hb.left_lt
  have hsn : s ≤ N := hs.1
  have haM_N : a + M ≤ N := le_trans hb.start_add_le hs.1
  have haN : a ≤ N := by omega
  have hMN : M ≤ N := by omega
  have hs0k : s₀ < k := hb.lt_right
  have hkN : k ≤ N := hb.right_le
  have hma : m < a := lt_of_le_of_lt hmk' hk'a
  have hAdm := hb.isAdmissible
  have hAeps : ε ≤ A := by
    have := hAdm.add_low_le
    omega
  have hAepB : A + ε ≤ B := hAdm.drop_add_le
  have hBD : B ≤ D := hAdm.high_le_depth
  have h2AV : 2 * A + Vr + ε ≤ B := hAdm.two_mul_drop_add_le
  have hy_lt : y' - y < (ε : ℤ) := (abs_lt.mp hy).2
  have hy_gt : -(ε : ℤ) < y' - y := (abs_lt.mp hy).1
  have hy_pos : 0 < ε := by
    have hpos : (0 : ℤ) < (ε : ℤ) := by omega
    exact_mod_cast hpos
  have hA_lt_y' : y - (A : ℤ) < y' := by
    have : (A : ℤ) ≥ (ε : ℤ) := by exact_mod_cast hAeps
    omega
  -- The block has a position of least label `y - A`.
  have hp0_exists : ∃ p₀, a ≤ p₀ ∧ p₀ ≤ a + M ∧ L p₀ = y - (A : ℤ) := by
    obtain ⟨w, hw⟩ := Set.mem_range.mp hb.isDepth.1
    obtain ⟨q, hqM, hqa⟩ := w.property
    refine ⟨a + q, Nat.le_add_right _ _, by omega, ?_⟩
    have hwval : (ℓ ∘ Subtype.val) w = (ℓ ∘ Subtype.val) (contourSegment c a M 0) - (D : ℤ) := hw
    have h0 : (ℓ ∘ Subtype.val) (contourSegment c a M 0) = ℓ (c a) := by
      change ℓ ((contourSegment c a M 0 : {v : V // ∃ q ≤ M, c (a + q) = v}) : V) = ℓ (c a)
      rw [coe_contourSegment c a (Nat.zero_le M), add_zero]
    have hLp0 : L (a + q) = (ℓ ∘ Subtype.val) w := by
      exact congrArg ℓ hqa
    calc L (a + q) = (ℓ ∘ Subtype.val) w := hLp0
      _ = (ℓ ∘ Subtype.val) (contourSegment c a M 0) - (D : ℤ) := hwval
      _ = ℓ (c a) - (D : ℤ) := by rw [h0]
      _ = y - (A : ℤ) := by
        rw [hb.label_start_eq]
        simp [hA, hD]
  have hblock_ge : ∀ q, q ≤ M → y - (A : ℤ) ≤ L (a + q) := by
    intro q hq
    have h0 : (ℓ ∘ Subtype.val) (contourSegment c a M 0) = ℓ (c a) := by
      change ℓ ((contourSegment c a M 0 : {v : V // ∃ q ≤ M, c (a + q) = v}) : V) = ℓ (c a)
      rw [coe_contourSegment c a (Nat.zero_le M), add_zero]
    have hleast : ∀ z ∈ Set.range (ℓ ∘ Subtype.val),
        (ℓ ∘ Subtype.val) (contourSegment c a M 0) - (D : ℤ) ≤ z := hb.isDepth.2
    have hle := hleast _ ⟨contourSegment c a M q, rfl⟩
    have hval : (ℓ ∘ Subtype.val) (contourSegment c a M q) = ℓ (c (a + q)) := by
      change ℓ ((contourSegment c a M q : {v : V // ∃ q ≤ M, c (a + q) = v}) : V) =
        ℓ (c (a + q))
      rw [coe_contourSegment c a hq]
    rw [h0, hval] at hle
    have hminval : ℓ (c a) - (D : ℤ) = y - (A : ℤ) := by
      rw [hb.label_start_eq]
      simp [hA, hD]
    rw [hminval] at hle
    simpa [L] using hle
  have hlabel_ge : ∀ r, k' ≤ r → r ≤ N → y - (A : ℤ) ≤ L r := by
    intro r hkr hrN
    by_cases hra : r ≤ a
    · have hle := hb.le_label r (by simpa [hk'] using hkr) (by simpa [ha] using hra)
      simpa [L, hA] using hle
    · have har : a < r := Nat.lt_of_not_ge hra
      by_cases hrM : r ≤ a + M
      · have hq : r - a ≤ M := by omega
        have heq : a + (r - a) = r := by omega
        have hle := hblock_ge (r - a) hq
        rwa [heq] at hle
      · have hMlt : a + M < r := Nat.lt_of_not_ge hrM
        by_cases hrs : r ≤ s
        · have hle := hb.lt_label r (by simpa [ha, hM] using hMlt.le) hrs
          have hleA : y - (A : ℤ) + (Q : ℤ) < L r := by
            simpa [L, hA, hQ] using hle
          have hle' : y - (A : ℤ) ≤ y - (A : ℤ) + (Q : ℤ) := by
            have : (0 : ℤ) ≤ (Q : ℤ) := by positivity
            omega
          exact le_trans hle' (le_of_lt hleA)
        · have hlt := hs.2.2 r (Nat.lt_of_not_ge hrs) hrN
          have hA0 : (0 : ℤ) ≤ (A : ℤ) := by positivity
          have : y - (A : ℤ) ≤ y := by omega
          exact le_trans this (le_of_lt (by simpa [L] using hlt))
  -- The position `j` is before `m`, and so before `N`.
  have hj_val : L j = y' := hj.1
  have hlj_val : ℓ (c j) = y' := by simpa [L] using hj.1
  have hjN : j ≤ N := by
    obtain ⟨p, hpN, hpcj⟩ := h.exists_eq (c j)
    have hjp : j ≤ p := by
      by_contra hnot
      have hpj : p < j := Nat.lt_of_not_ge hnot
      have hlt := hj.2 p hpj
      simp only at hlt
      rw [hpcj] at hlt
      have hlj : ℓ (c j) = y' := hj.1
      omega
    exact le_trans (le_trans hjp (le_of_lt (hjm p hpN hpcj))) hm
  have hjm' : j < m := by
    obtain ⟨p, hpN, hpcj⟩ := h.exists_eq (c j)
    have hjp : j ≤ p := by
      by_contra hnot
      have hpj : p < j := Nat.lt_of_not_ge hnot
      have hlt := hj.2 p hpj
      simp only at hlt
      rw [hpcj] at hlt
      have hlj : ℓ (c j) = y' := hj.1
      omega
    exact lt_of_le_of_lt hjp (hjm p hpN hpcj)
  -- Step 1: the last edge is drawn from a corner of `x` after all visits of `c j`.
  obtain ⟨p, hpN, hp_after, hpx, htarget⟩ := hedge
  have hxp_mem : some x ∈ ω.support := ω.end_mem_support
  have hp_le_s0 : p ≤ s₀ := hu x hxp_mem p hpN hpx
  have hp_lt_k : p < k := lt_of_le_of_lt hp_le_s0 hs0k
  have hp_lt_N : p < N := lt_of_lt_of_le hp_lt_k hkN
  obtain ⟨hlab_cj, hcases_target⟩ :=
    IsCyclicCornerGraph.exists_of_isCyclicTarget h hpN htarget
  have hLp : L p = y' + 1 := by
    have hlj : ℓ (c j) = y' := hj.1
    have := hlab_cj
    simp only [L] at hlj ⊢
    omega
  have haround : ∃ q ≤ p, c q = c j ∧
      (∀ r, p ≤ r → r ≤ N → ℓ (c p) ≤ ℓ (c r)) ∧
      ∀ r < q, ℓ (c p) ≤ ℓ (c r) := by
    rcases hcases_target with ⟨q, hpq, hqN, hcq, _⟩ | haround
    · exact False.elim (by have := hp_after q hqN hcq; omega)
    · exact haround
  obtain ⟨q, hq_p, hcq, hlab_pN, _⟩ := haround
  have hp_gt_a : a < p := by
    obtain ⟨p₀, hap₀, hp₀N, hLp₀⟩ := hp0_exists
    by_contra hnot
    have hp_le_a : p ≤ a := Nat.le_of_not_gt hnot
    have hp₀N' : p₀ ≤ N := le_trans hp₀N haM_N
    have hle := hlab_pN p₀ (le_trans hp_le_a hap₀) hp₀N'
    have hle' : L p ≤ L p₀ := by simpa [L] using hle
    omega
  have hlx : ℓ x = y' + 1 := by
    rw [← hpx]
    exact hLp
  -- Inner vertices of the walk.
  let Inner : V → Prop := fun v => ∃ r ≤ N, c r = v ∧ k' < r ∧ r < k
  have inner_all : ∀ v, some v ∈ ω.support → Inner v → ∀ r ≤ N, c r = v →
      k' < r ∧ r < k := by
    intro v hv ⟨r₂, hr₂N, hcr₂, hk'r₂, hr₂k⟩ r₁ hr₁N hcr₁
    have hr₁k : r₁ < k := lt_of_le_of_lt (hu v hv r₁ hr₁N hcr₁) hs0k
    refine ⟨?_, hr₁k⟩
    by_contra hnot
    have hr₁k' : r₁ ≤ k' := Nat.le_of_not_gt hnot
    have hveq : v = c k' := by
      rcases lt_or_eq_of_le hr₁k' with hlt | heq
      · have hck'k : c k' = c k := by simpa [hk', hk] using hb.left_eq_right
        have heq2 := h.eq_of_lt r₁ r₂ k' k (by omega) (by omega) (by omega) hkN
          (hcr₁.trans hcr₂.symm) hck'k
        exact hcr₁.symm.trans heq2
      · rw [heq] at hcr₁
        exact hcr₁.symm
    have hckv : c k = v := by
      rw [hveq]
      simpa [hk', hk] using hb.left_eq_right.symm
    have := hu v hv k hkN hckv
    omega
  have hx_inner : Inner x := ⟨p, hpN, hpx, by omega, hp_lt_k⟩
  have hz_not_inner : ¬ Inner z := by
    rintro hinner
    obtain ⟨pz, hpzN, hcpz, hnot⟩ := hz
    have := inner_all z ω.start_mem_support hinner pz hpzN hcpz
    exact hnot (by simpa [hk', hk] using this)
  -- Index the vertices of the walk.
  let vv : ℕ → V := fun i => Classical.choose (exists_some_getVert ω hnone i)
  have hvv : ∀ i, ω.getVert i = some (vv i) := fun i => Classical.choose_spec
      (exists_some_getVert ω hnone i)
  have hvv0 : vv 0 = z := by
    have h0 := hvv 0
    rw [SimpleGraph.Walk.getVert_zero] at h0
    exact (Option.some.inj h0).symm
  have hvvn : vv ω.length = x := by
    have hn := hvv ω.length
    rw [SimpleGraph.Walk.getVert_length] at hn
    exact (Option.some.inj hn).symm
  have hvv_mem : ∀ i, some (vv i) ∈ ω.support := fun i => by
    rw [← hvv i]
    exact SimpleGraph.Walk.getVert_mem_support ω i
  -- The last index whose vertex is not inner.
  let P : ℕ → Prop := fun i => ¬ Inner (vv i)
  let S := (Finset.range (ω.length + 1)).filter P
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    change ¬ Inner (vv 0)
    rw [hvv0]
    exact hz_not_inner
  have hSne : S.Nonempty := ⟨0, h0S⟩
  let i₁ := S.max' hSne
  have hi₁S : i₁ ∈ S := Finset.max'_mem S hSne
  have hi₁le : i₁ ≤ ω.length := by
    have := (Finset.mem_filter.mp hi₁S).1
    simp only [Finset.mem_range] at this
    omega
  have hi₁not : ¬ Inner (vv i₁) := (Finset.mem_filter.mp hi₁S).2
  have hmaxP : ∀ i, i ≤ ω.length → ¬ Inner (vv i) → i ≤ i₁ := by
    intro i hi hni
    have hiS : i ∈ S := by
      simp only [S, P, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hni⟩
    exact Finset.le_max' S i hiS
  have hi₁lt : i₁ < ω.length := by
    by_contra hnot
    have hle : ω.length ≤ i₁ := Nat.le_of_not_gt hnot
    have heq : i₁ = ω.length := le_antisymm hi₁le hle
    have hxnot : ¬ Inner x := by
      rw [← hvvn, ← heq]
      exact hi₁not
    exact hxnot hx_inner
  have hinner_after : ∀ i, i₁ < i → i ≤ ω.length → Inner (vv i) := by
    intro i hlt hle
    by_contra hni
    have hle' := hmaxP i hle hni
    omega
  let y0 := vv i₁
  let v := vv (i₁ + 1)
  have hy0_mem : some y0 ∈ ω.support := hvv_mem i₁
  have hv_mem : some v ∈ ω.support := hvv_mem (i₁ + 1)
  have hy0_not : ¬ Inner y0 := hi₁not
  have hv_inner : Inner v := hinner_after (i₁ + 1) (by omega) (by omega)
  have hadj : G.Adj (some y0) (some v) := by
    have h := ω.adj_getVert_succ (i := i₁) hi₁lt
    rwa [hvv i₁, hvv (i₁ + 1)] at h
  -- The edge is drawn from a corner of `y0`, directly to a visit of `v`.
  obtain ⟨r, hrN, hr⟩ := (hG (some y0) (some v)).mp hadj
  have hnot_v : ¬ ∃ p₁, p₁ < N ∧ c p₁ = v ∧ IsCyclicTarget c N ℓ p₁ (some y0) := by
    rintro ⟨p₁, hp₁N, hp₁v, ht⟩
    obtain ⟨hlab_y0, hcases⟩ :=
      IsCyclicCornerGraph.exists_of_isCyclicTarget h (le_of_lt hp₁N) ht
    have hp₁_inner := inner_all v hv_mem hv_inner p₁ (le_of_lt hp₁N) hp₁v
    rcases hcases with ⟨q₁, hq₁, hq₁N, hcq₁, _⟩ | ⟨q₁, hq₁_p₁, hcq₁, _, hbefore⟩
    · have hq₁k := lt_of_le_of_lt (hu y0 hy0_mem q₁ hq₁N hcq₁) hs0k
      exact hy0_not ⟨q₁, hq₁N, hcq₁, lt_trans hp₁_inner.1 hq₁, hq₁k⟩
    · have hfirst_y0 : ∀ p' < q₁, ℓ (c q₁) < ℓ (c p') := by
        intro p' hp'
        have hle := hbefore p' hp'
        have hlab : ℓ (c q₁) = ℓ (c p₁) - 1 := by
          rw [hcq₁]
          exact hlab_y0
        omega
      exact hfirst y0 hy0_mem q₁ hfirst_y0 hcq₁
  have hcorner_y0 : ∃ p₁, p₁ < N ∧ c p₁ = y0 ∧ IsCyclicTarget c N ℓ p₁ (some v) := by
    rcases hr with ⟨heq, ht⟩ | ⟨heq, ht⟩
    · exact ⟨r, hrN, (Option.some.inj heq).symm, ht⟩
    · exfalso
      exact hnot_v ⟨r, hrN, (Option.some.inj heq).symm, ht⟩
  obtain ⟨p₁, hp₁N, hp₁y0, ht_v⟩ := hcorner_y0
  obtain ⟨hlab_v, hcases_v⟩ :=
    IsCyclicCornerGraph.exists_of_isCyclicTarget h (le_of_lt hp₁N) ht_v
  have hp₁_le_s0 : p₁ ≤ s₀ := hu y0 hy0_mem p₁ (le_of_lt hp₁N) hp₁y0
  have hp₁_lt_k : p₁ < k := lt_of_le_of_lt hp₁_le_s0 hs0k
  have hp₁_le_k' : p₁ ≤ k' := by
    by_contra hnot
    have hk'p₁ : k' < p₁ := Nat.lt_of_not_ge hnot
    exact hy0_not ⟨p₁, le_of_lt hp₁N, hp₁y0, hk'p₁, hp₁_lt_k⟩
  have hdirect : ∃ q₁, p₁ < q₁ ∧ q₁ ≤ N ∧ c q₁ = v ∧
      ∀ r, p₁ ≤ r → r < q₁ → ℓ y0 ≤ ℓ (c r) := by
    rcases hcases_v with hdir | haround
    · obtain ⟨q₁, hq, hqN, hcq, hmin⟩ := hdir
      refine ⟨q₁, hq, hqN, hcq, ?_⟩
      intro r hr1 hr2
      have hle := hmin r hr1 hr2
      rwa [hp₁y0] at hle
    · obtain ⟨q₁, hq₁_p₁, hcq₁, _, hbefore⟩ := haround
      exfalso
      have hfirst_v : ∀ p' < q₁, ℓ (c q₁) < ℓ (c p') := by
        intro p' hp'
        have hle := hbefore p' hp'
        have hlv' : ℓ v = ℓ y0 - 1 := by
          rw [← hp₁y0]
          exact hlab_v
        have hlvq : ℓ (c q₁) = ℓ y0 - 1 := by
          rw [hcq₁]
          exact hlv'
        omega
      exact hfirst v hv_mem q₁ hfirst_v hcq₁
  obtain ⟨q₁, hq₁gt, hq₁N, hcq₁, hmin_seg⟩ := hdirect
  have hv_all := inner_all v hv_mem hv_inner q₁ hq₁N hcq₁
  have hlv : ℓ v = ℓ y0 - 1 := by
    rw [← hp₁y0]
    exact hlab_v
  have hLk'_ge : ℓ y0 ≤ L k' := by
    have hle := hmin_seg k' hp₁_le_k' (by omega)
    simpa [L, hcq₁] using hle
  have hLk'_le : L k' ≤ y + (Vr : ℤ) := by
    have hle := hb.label_left_le
    simpa [L, hk', hVr] using hle
  have hlv_bound : ℓ v ≤ y + (Vr : ℤ) - 1 := by
    omega

  -- Step 3: an inner vertex is visited only before `a` or only after `a`.
  obtain ⟨p_a, hs0_pa, hpaN, hcpa⟩ := hb.exists_visit
  have hcpa_a : c p_a = c a := by simpa [ha] using hcpa
  have inner_side : ∀ u, some u ∈ ω.support → Inner u →
      (∀ r ≤ N, c r = u → r < a) ∨ (∀ r ≤ N, c r = u → a < r) := by
    intro u hu_mem hu_inner
    by_cases hex : ∃ r ≤ N, c r = u ∧ a < r
    · right
      intro r hrN hcr
      have hnot_eq : r ≠ a := by
        intro hra
        have hcau : c a = u := by rw [← hra]; exact hcr
        have hpau : c p_a = u := hcpa_a.trans hcau
        have := hu u hu_mem p_a hpaN hpau
        omega
      by_contra hnot
      have hra_le : r ≤ a := Nat.le_of_not_gt hnot
      rcases lt_or_eq_of_le hra_le with hlt | heq
      · obtain ⟨r₂, hr₂N, hcr₂, har₂⟩ := hex
        have hr₂pa : r₂ < p_a := lt_of_le_of_lt (hu u hu_mem r₂ hr₂N hcr₂) hs0_pa
        have hsame := h.eq_of_lt r r₂ a p_a (by omega) (by omega) (by omega) hpaN
          (hcr.trans hcr₂.symm) hcpa_a.symm
        have hcau : c a = u := hsame.symm.trans hcr
        have hpau : c p_a = u := hcpa_a.trans hcau
        have := hu u hu_mem p_a hpaN hpau
        omega
      · exact hnot_eq heq
    · left
      intro r hrN hcr
      by_contra hnot
      have har : a ≤ r := Nat.le_of_not_gt hnot
      rcases lt_or_eq_of_le har with hlt | heq
      · exact hex ⟨r, hrN, hcr, hlt⟩
      · have hcau : c a = u := by rw [heq]; exact hcr
        have hpau : c p_a = u := hcpa_a.trans hcau
        have := hu u hu_mem p_a hpaN hpau
        omega
  have hx_after : ∀ r ≤ N, c r = x → a < r := by
    rcases inner_side x hxp_mem hx_inner with hbefore | hafter
    · exfalso
      have := hbefore p hpN hpx
      omega
    · exact hafter
  have hx_no_lt : ¬ ∃ r ≤ N, c r = x ∧ r < a := by
    rintro ⟨r, hrN, hcr, hlt⟩
    have := hx_after r hrN hcr
    omega
  -- Cut the walk before the last suffix with no visit before `a`.
  have hex_i₂ : ∃ t, i₁ + 1 + t ≤ ω.length ∧
      ∀ i, i₁ + 1 + t ≤ i → i ≤ ω.length →
        ¬ ∃ r ≤ N, c r = vv i ∧ r < a := by
    refine ⟨ω.length - (i₁ + 1), by omega, ?_⟩
    intro i hi1 hi2 hlt
    have hi_eq : i = ω.length := by omega
    subst hi_eq
    rw [hvvn] at hlt
    exact hx_no_lt hlt
  let t₂ := Nat.find hex_i₂
  let i₂ := i₁ + 1 + t₂
  have hi₂_spec := Nat.find_spec hex_i₂
  have hi₂_ge : i₁ + 1 ≤ i₂ := by dsimp [i₂]; omega
  have hi₂le : i₂ ≤ ω.length := hi₂_spec.1
  have hi₂_no_lt : ∀ i, i₂ ≤ i → i ≤ ω.length →
      ¬ ∃ r ≤ N, c r = vv i ∧ r < a := hi₂_spec.2
  have hpre_lt : i₁ + 1 < i₂ → ∃ r ≤ N, c r = vv (i₂ - 1) ∧ r < a := by
    intro hgt
    have htpos : 0 < t₂ := by dsimp [i₂] at hgt; omega
    have hlt_t : t₂ - 1 < t₂ := by omega
    have hfail := Nat.find_min hex_i₂ hlt_t
    have hstart_le : i₁ + 1 + (t₂ - 1) ≤ ω.length := by dsimp [i₂] at hi₂le; omega
    have hnot2 : ¬ ∀ i, i₁ + 1 + (t₂ - 1) ≤ i → i ≤ ω.length →
        ¬ ∃ r ≤ N, c r = vv i ∧ r < a := fun hp => hfail ⟨hstart_le, hp⟩
    push Not at hnot2
    obtain ⟨i, hge, hile, hvis⟩ := hnot2
    have hstart_eq : i₁ + 1 + (t₂ - 1) = i₂ - 1 := by dsimp [i₂]; omega
    have hieq : i = i₂ - 1 := by
      by_contra hne
      have hi₂le' : i₂ ≤ i := by omega
      exact hi₂_no_lt i hi₂le' hile hvis
    rw [← hieq]
    exact hvis
  have hi₂_inner : Inner (vv i₂) := by
    by_cases hgt : i₁ + 1 < i₂
    · exact hinner_after i₂ (by omega) hi₂le
    · have hi₂_eq : i₂ = i₁ + 1 := by omega
      rw [hi₂_eq]
      exact hv_inner
  have hw_after : ∀ r ≤ N, c r = vv i₂ → a < r := by
    have hsome : ∃ r ≤ N, c r = vv i₂ := h.exists_eq (vv i₂)
    rcases inner_side (vv i₂) (hvv_mem i₂) hi₂_inner with hbefore | hafter
    · exfalso
      obtain ⟨r, hrN, hcr⟩ := hsome
      have hrlt := hbefore r hrN hcr
      exact hi₂_no_lt i₂ le_rfl hi₂le ⟨r, hrN, hcr, hrlt⟩
    · exact hafter
  -- A vertex `w = vv i₂` and a visit `q_w > a` with all labels from `a` to `q_w` larger.
  have hw_claim : ∃ q_w, q_w ≤ N ∧ c q_w = vv i₂ ∧ a < q_w ∧
      ∀ r, a ≤ r → r < q_w → ℓ (vv i₂) < ℓ (c r) := by
    by_cases hgt : i₁ + 1 < i₂
    · let x' := vv (i₂ - 1)
      have hx'_inner : Inner x' := by
        have hlt1 : i₁ < i₂ - 1 := by omega
        have hlt2 : i₂ - 1 ≤ ω.length := by omega
        exact hinner_after (i₂ - 1) hlt1 hlt2
      have hx'_mem : some x' ∈ ω.support := hvv_mem (i₂ - 1)
      have hx'_has_lt : ∃ r ≤ N, c r = x' ∧ r < a := hpre_lt hgt
      have hx'_before : ∀ r ≤ N, c r = x' → r < a := by
        rcases inner_side x' hx'_mem hx'_inner with hbefore | hafter
        · exact hbefore
        · obtain ⟨r, hrN, hcr, hlt⟩ := hx'_has_lt
          have := hafter r hrN hcr
          omega
      have hw_after' : ∀ r ≤ N, c r = vv i₂ → a < r := hw_after
      have hadj' : G.Adj (some x') (some (vv i₂)) := by
        have h := ω.adj_getVert_succ (i := i₂ - 1) (by omega)
        have heq1 : i₂ - 1 + 1 = i₂ := by omega
        rw [heq1, hvv (i₂ - 1), hvv i₂] at h
        exact h
      obtain ⟨r, hrN, hr⟩ := (hG (some x') (some (vv i₂))).mp hadj'
      have hnot_corner_w : ¬ ∃ p₁, p₁ < N ∧ c p₁ = vv i₂ ∧
          IsCyclicTarget c N ℓ p₁ (some x') := by
        rintro ⟨p₁, hp₁N, hp₁w, ht⟩
        obtain ⟨hlab_x', hcases⟩ :=
          IsCyclicCornerGraph.exists_of_isCyclicTarget h (le_of_lt hp₁N) ht
        rcases hcases with ⟨q, hq, hqN, hcq, _⟩ | ⟨q, hq_p, hcq, _, hbefore⟩
        · have hpa : a < p₁ := hw_after' p₁ (le_of_lt hp₁N) hp₁w
          have hqa := hx'_before q hqN hcq
          omega
        · have hfirst_x' : ∀ r' < q, ℓ (c q) < ℓ (c r') := by
            intro r' hr'
            have hle := hbefore r' hr'
            have hlab : ℓ (c q) = ℓ (c p₁) - 1 := by
              rw [hcq]
              exact hlab_x'
            omega
          exact hfirst x' hx'_mem q hfirst_x' hcq
      have hcorner_x' : ∃ p₁, p₁ < N ∧ c p₁ = x' ∧
          IsCyclicTarget c N ℓ p₁ (some (vv i₂)) := by
        rcases hr with ⟨heq, ht⟩ | ⟨heq, ht⟩
        · exact ⟨r, hrN, (Option.some.inj heq).symm, ht⟩
        · exfalso
          exact hnot_corner_w ⟨r, hrN, (Option.some.inj heq).symm, ht⟩
      obtain ⟨p', hp'N, hp'x', ht_w⟩ := hcorner_x'
      obtain ⟨hlab_w', hcases_w⟩ :=
        IsCyclicCornerGraph.exists_of_isCyclicTarget h (le_of_lt hp'N) ht_w
      have hp'_lt_a : p' < a := hx'_before p' (le_of_lt hp'N) hp'x'
      have hlabw' : ℓ (vv i₂) = ℓ x' - 1 := by
        rw [hp'x'] at hlab_w'
        exact hlab_w'
      have hdirect_w : ∃ q_w, p' < q_w ∧ q_w ≤ N ∧ c q_w = vv i₂ ∧
          ∀ r, p' ≤ r → r < q_w → ℓ x' ≤ ℓ (c r) := by
        rcases hcases_w with hdir | haround
        · obtain ⟨q_w, hq, hqN, hcq, hmin⟩ := hdir
          refine ⟨q_w, hq, hqN, hcq, ?_⟩
          intro r hr1 hr2
          have hle := hmin r hr1 hr2
          rwa [hp'x'] at hle
        · obtain ⟨q_w, hq_wp, hcq_w, _, hbefore⟩ := haround
          exfalso
          have hfirst_w : ∀ r' < q_w, ℓ (c q_w) < ℓ (c r') := by
            intro r' hr'
            have hle := hbefore r' hr'
            have hlabw : ℓ (c q_w) = ℓ x' - 1 := by
              rw [hcq_w]
              exact hlabw'
            omega
          exact hfirst (vv i₂) (hvv_mem i₂) q_w hfirst_w hcq_w
      obtain ⟨q_w, hp'q, hq_wN, hcq_w, hmin_w⟩ := hdirect_w
      refine ⟨q_w, hq_wN, hcq_w, hw_after' q_w hq_wN hcq_w, ?_⟩
      intro r har hrq
      have hle := hmin_w r (le_trans (le_of_lt hp'_lt_a) har) hrq
      omega
    · have hi₂_eq : i₂ = i₁ + 1 := by omega
      have hw_eq : vv i₂ = v := by rw [hi₂_eq]
      refine ⟨q₁, hq₁N, ?_, ?_, ?_⟩
      · rw [hw_eq]
        exact hcq₁
      · exact hw_after q₁ hq₁N (hcq₁.trans hw_eq.symm)
      · intro r har hrq
        have hle := hmin_seg r (le_trans (le_trans hp₁_le_k' (le_of_lt hk'a)) har) hrq
        have : ℓ (vv i₂) = ℓ y0 - 1 := by
          rw [hw_eq]
          exact hlv
        omega
  obtain ⟨q_w, hq_wN, hcq_w, haq_w, hq_w_min⟩ := hw_claim
  -- Step 4: height bounds and the indices in the cut graph.
  have hadj_xj : G.Adj (some x) (some (c j)) := by
    rw [hG]
    exact ⟨p, hp_lt_N, Or.inl ⟨congrArg some hpx.symm, htarget⟩⟩
  let Pgeo := ω.append hadj_xj.toWalk
  have hPgeolen : Pgeo.length = G.dist (some z) (some (c j)) := by
    have hcast : (Pgeo.length : ℤ) = (G.dist (some z) (some (c j)) : ℤ) := by
      simp only [Pgeo, SimpleGraph.Walk.length_append, SimpleGraph.Adj.length_toWalk]
      push_cast
      exact hω
    exact_mod_cast hcast
  have hωsub : ω.IsSubwalk Pgeo := SimpleGraph.Walk.isSubwalk_of_append_left rfl
  have hPgeo_getVert_le : ∀ i ≤ ω.length, Pgeo.getVert i = some (vv i) := by
    intro i hi
    simp only [Pgeo, SimpleGraph.Walk.getVert_append', hi, ↓reduceIte]
    exact hvv i
  have hdist_vx : G.dist (some v) (some x) = ω.length - (i₁ + 1) := by
    have h := dist_getVert_eq_of_subwalk ω Pgeo hPgeolen hωsub (i := i₁ + 1) (j := ω.length)
      (by omega) le_rfl
    rw [hvv (i₁ + 1), hvv ω.length, hvvn] at h
    exact h
  have hdist_vw : G.dist (some v) (some (vv i₂)) = i₂ - (i₁ + 1) := by
    have h := dist_getVert_eq_of_subwalk ω Pgeo hPgeolen hωsub (i := i₁ + 1) (j := i₂)
      (by omega) hi₂le
    rw [hvv (i₁ + 1), hvv i₂] at h
    exact h
  have hdist_wx : G.dist (some (vv i₂)) (some x) = ω.length - i₂ := by
    have h := dist_getVert_eq_of_subwalk ω Pgeo hPgeolen hωsub (i := i₂) (j := ω.length)
      hi₂le le_rfl
    rw [hvv i₂, hvv ω.length, hvvn] at h
    exact h
  have hdist_zw : G.dist (some z) (some (vv i₂)) = i₂ := by
    have h := dist_getVert_eq_of_subwalk Pgeo Pgeo hPgeolen (SimpleGraph.Walk.isSubwalk_rfl Pgeo)
      (i := 0) (j := i₂) (by omega) (by omega)
    rw [SimpleGraph.Walk.getVert_zero, hPgeo_getVert_le i₂ hi₂le] at h
    exact h
  have hdist_wj : G.dist (some (vv i₂)) (some (c j)) = Pgeo.length - i₂ := by
    have h := dist_getVert_eq_of_subwalk Pgeo Pgeo hPgeolen (SimpleGraph.Walk.isSubwalk_rfl Pgeo)
      (i := i₂) (j := Pgeo.length) (by omega) le_rfl
    rw [hPgeo_getVert_le i₂ hi₂le, SimpleGraph.Walk.getVert_length] at h
    exact h
  have hdist_vx_bound : (G.dist (some v) (some x) : ℤ) ≤
      ℓ v + ℓ x - 2 * (y - (A : ℤ)) + 2 := by
    rcases le_total q₁ p with hqp | hpq
    · have hle := IsCyclicCornerGraph.dist_le_add_sub h hN hG (a := y - (A : ℤ))
        (p := q₁) (q := p) hqp hpN (fun r hrq hrp => ?_)
      · rw [hcq₁, hpx] at hle
        exact hle
      · simpa [L] using hlabel_ge r (le_trans (le_of_lt hv_all.1) hrq) (le_trans hrp hpN)
    · have hle := IsCyclicCornerGraph.dist_le_add_sub h hN hG (a := y - (A : ℤ))
        (p := p) (q := q₁) hpq hq₁N (fun r hrp hrq => ?_)
      · rw [hpx, hcq₁] at hle
        rw [SimpleGraph.dist_comm]
        linarith [hle]
      · simpa [L] using hlabel_ge r (le_trans (le_of_lt (lt_trans hk'a hp_gt_a)) hrp)
          (le_trans hrq hq₁N)
  have hsum_vwx : G.dist (some v) (some x) =
      G.dist (some v) (some (vv i₂)) + G.dist (some (vv i₂)) (some x) := by
    rw [hdist_vx, hdist_vw, hdist_wx]
    omega
  have hlip_vw : ℓ (vv i₂) - ℓ v ≤ (G.dist (some v) (some (vv i₂)) : ℤ) := by
    have h := IsCyclicCornerGraph.abs_sub_le_dist h hN hG v (vv i₂)
    have h2 : -(ℓ v - ℓ (vv i₂)) ≤ |ℓ v - ℓ (vv i₂)| := neg_le_abs _
    omega
  have hlip_wx : ℓ (vv i₂) - ℓ x ≤ (G.dist (some (vv i₂)) (some x) : ℤ) := by
    have h := IsCyclicCornerGraph.abs_sub_le_dist h hN hG (vv i₂) x
    have h2 : ℓ (vv i₂) - ℓ x ≤ |ℓ (vv i₂) - ℓ x| := le_abs_self _
    omega
  have hheight_w : 2 * ℓ (vv i₂) ≤ ℓ v + ℓ x + (G.dist (some v) (some x) : ℤ) := by
    have hsum : (G.dist (some v) (some x) : ℤ) =
        (G.dist (some v) (some (vv i₂)) : ℤ) +
          (G.dist (some (vv i₂)) (some x) : ℤ) := by
      exact_mod_cast hsum_vwx
    omega
  have hℓw_le : ℓ (vv i₂) ≤ y + (Vr : ℤ) + (A : ℤ) + (ε : ℤ) := by
    have h1 : ℓ (vv i₂) ≤ ℓ v + ℓ x - (y - (A : ℤ)) + 1 := by omega
    omega
  let i' : ℤ := ℓ (vv i₂) - (y - (A : ℤ))
  have hi'_B : i' ≤ (B : ℤ) := by
    have h2AV' : 2 * (A : ℤ) + (Vr : ℤ) + (ε : ℤ) ≤ (B : ℤ) := by exact_mod_cast h2AV
    dsimp [i']
    omega
  have hi'_D : i' ≤ (D : ℤ) := le_trans hi'_B (by exact_mod_cast hBD)
  let r : ℕ := ((D : ℤ) - i').toNat
  have hr_cast : (r : ℤ) = (D : ℤ) - i' := by
    have hnonneg : 0 ≤ (D : ℤ) - i' := by omega
    exact Int.toNat_of_nonneg hnonneg
  have hca_label : ℓ (c a) = y - (A : ℤ) + (D : ℤ) := by
    simpa [hA, hD, ha] using hb.label_start_eq
  have hw_label_r : ℓ (vv i₂) = ℓ (c a) - (r : ℤ) := by
    rw [hca_label, hr_cast]
    dsimp [i']
    omega
  -- Step 5: rotate the contour to the least-label position and retract.
  have hstart_eq : c a = c (a + M) := by simpa [ha, hM] using hb.start_eq
  let rot : ℕ → V := fun q => c ((m + q) % N)
  have hrot : IsLabelledContour rot N ℓ := h.rotate hN m
  have hGrot : IsCyclicCornerGraph rot N ℓ G :=
    (isCyclicCornerGraph_rotate_iff h hN m).mpr hG
  have hrot0 : rot 0 = c m := by
    dsimp [rot]
    exact c_mod_of_le h hm
  have hmin_rot : ∀ v, ℓ (rot 0) ≤ ℓ v := fun v => by rw [hrot0]; exact hmin v
  let a' : ℕ := a - m
  have hm_a' : m + a' = a := Nat.add_sub_of_le (le_of_lt hma)
  have ha'M : a' + M ≤ N := by dsimp [a']; omega
  have hrot_block : ∀ q ≤ M, rot (a' + q) = c (a + q) := by
    intro q hq
    dsimp [rot]
    have hsum : m + (a' + q) = a + q := by dsimp [a']; omega
    rw [hsum]
    exact c_mod_of_le h (by omega)
  have hrot_a' : rot a' = c a := by
    have := hrot_block 0 (Nat.zero_le M)
    simpa using this
  have hrot_a'M : rot (a' + M) = c (a + M) := hrot_block M le_rfl
  have ha_rot : rot a' = rot (a' + M) := by
    rw [hrot_a', hrot_a'M, hstart_eq]
  have hseg_rot : IsLabelledContour (contourSegment rot a' M) M (ℓ ∘ Subtype.val) :=
    hrot.isLabelledContour_contourSegment ha'M ha_rot
  have hseg : IsLabelledContour (contourSegment c a M) M (ℓ ∘ Subtype.val) :=
    h.isLabelledContour_contourSegment haM_N hstart_eq
  have hsame : IsSameContour (contourSegment c a M) (ℓ ∘ Subtype.val)
      (contourSegment rot a' M) (ℓ ∘ Subtype.val) M 0 :=
    isSameContour_contourSegment ℓ hrot_block
  have hleftTraversal_rot : IsLeftTraversal (contourSegment rot a' M) M
      (ℓ ∘ Subtype.val) D Q B δ := by
    have hleft_orig : IsLeftTraversal (contourSegment c a M) M (ℓ ∘ Subtype.val) D Q B δ := by
      simpa [hD, hQ, hB, ha, hM] using hb.isLeftTraversal
    exact (IsSameContour.isLeftTraversal_iff hsame hseg hseg_rot).2 hleft_orig
  -- No visit of a walk vertex in the part before `a`.
  have hrot_before_ne : ∀ i, i₂ ≤ i → i ≤ ω.length → ∀ p ≤ a', rot p ≠ vv i := by
    intro i hi1 hi2 p hp hrotp
    have hinner_i : Inner (vv i) := hinner_after i (by omega) hi2
    have hsome : ∃ r ≤ N, c r = vv i := h.exists_eq (vv i)
    have hafter_i : ∀ r ≤ N, c r = vv i → a < r := by
      rcases inner_side (vv i) (hvv_mem i) hinner_i with hbefore | hafter
      · exfalso
        obtain ⟨r0, hr0N, hcr0⟩ := hsome
        exact hi₂_no_lt i hi1 hi2 ⟨r0, hr0N, hcr0, hbefore r0 hr0N hcr0⟩
      · exact hafter
    have hrot_eq : rot p = c (m + p) := by
      dsimp [rot]
      exact c_mod_of_le h (by dsimp [a'] at hp; omega)
    have hc_eq : c (m + p) = vv i := hrot_eq.symm.trans hrotp
    have hmpN : m + p ≤ N := by dsimp [a'] at hp; omega
    have hgt := hafter_i (m + p) hmpN hc_eq
    omega
  have hrot_before_ne_cj : ∀ p ≤ a', rot p ≠ c j := by
    intro p hp hrotp
    have hrot_eq : rot p = c (m + p) := by
      dsimp [rot]
      exact c_mod_of_le h (by dsimp [a'] at hp; omega)
    have hc_eq : c (m + p) = c j := hrot_eq.symm.trans hrotp
    have hlt := hjm (m + p) (by dsimp [a'] at hp; omega) hc_eq
    have hle : m ≤ m + p := Nat.le_add_right m p
    omega
  -- The walk from `w` to `c j` along the geodesic.
  let ωwj : G.Walk (some (vv i₂)) (some (c j)) :=
    (Pgeo.drop i₂).copy (hPgeo_getVert_le i₂ hi₂le) rfl
  have hωwj_len : ωwj.length = G.dist (some (vv i₂)) (some (c j)) := by
    rw [hdist_wj]
    simp only [ωwj, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, Pgeo,
      SimpleGraph.Walk.length_append]
  have hωwj_prop : ∀ u ∈ ωwj.support, ∃ v : V, u = some v ∧
      ∀ p q, p ≤ a' → a' + M ≤ q → q ≤ N →
        rot p = v → rot q = v → v = rot a' := by
    intro u hu
    rw [show ωwj.support = (Pgeo.drop i₂).support by simp [ωwj]] at hu
    obtain ⟨k, hkget, hkle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
    let kidx : ℕ := i₂ + k
    have hkget' : Pgeo.getVert kidx = u := by
      dsimp [kidx]
      rw [← SimpleGraph.Walk.drop_getVert Pgeo i₂ k]
      exact hkget
    have hkle' : kidx ≤ ω.length + 1 := by
      have hdrop_len : (Pgeo.drop i₂).length = Pgeo.length - i₂ :=
        SimpleGraph.Walk.drop_length Pgeo i₂
      have hPgeo_len : Pgeo.length = ω.length + 1 := by
        simp [Pgeo, SimpleGraph.Walk.length_append]
      dsimp [kidx] at *
      omega
    by_cases hleω : kidx ≤ ω.length
    · have hu_eq : u = some (vv kidx) := by
        rw [← hkget', hPgeo_getVert_le kidx hleω]
      refine ⟨vv kidx, hu_eq, ?_⟩
      intro p q hp _ _ hrotp _
      exact (hrot_before_ne kidx (by dsimp [kidx]; omega) hleω p hp hrotp).elim
    · have hkidx_eq : kidx = ω.length + 1 := by omega
      have hu_eq : u = some (c j) := by
        rw [← hkget', hkidx_eq, show ω.length + 1 = Pgeo.length by
          simp [Pgeo, SimpleGraph.Walk.length_append]]
        rw [SimpleGraph.Walk.getVert_length]
      refine ⟨c j, hu_eq, ?_⟩
      intro p q hp _ _ hrotp _
      exact (hrot_before_ne_cj p hp hrotp).elim
  have hΦ_le_walk : (cutGraph (contourSegment rot a' M) M (ℓ ∘ Subtype.val)).dist
      (segmentRetract rot ℓ a' M (vv i₂)) (segmentRetract rot ℓ a' M (c j)) ≤ ωwj.length :=
    IsLabelledContour.dist_segmentRetract_le hrot hGrot hmin_rot ha'M ha_rot ωwj hωwj_prop
  have hi0_nonneg : 0 ≤ (A : ℤ) + (y' - y) := by
    have hA' : (ε : ℤ) ≤ (A : ℤ) := by exact_mod_cast hAeps
    omega
  let i₀ : ℕ := ((A : ℤ) + (y' - y)).toNat
  have hi₀_cast : (i₀ : ℤ) = (A : ℤ) + (y' - y) := Int.toNat_of_nonneg hi0_nonneg
  have hQ_i₀ : Q ≤ i₀ := by
    have hlow : (ε : ℤ) + (Q : ℤ) ≤ (A : ℤ) := by exact_mod_cast hAdm.add_low_le
    have : (Q : ℤ) ≤ (i₀ : ℤ) := by rw [hi₀_cast]; omega
    exact_mod_cast this
  have hi₀_B : i₀ ≤ B := by
    have hupper : (A : ℤ) + (ε : ℤ) ≤ (B : ℤ) := by exact_mod_cast hAepB
    have : (i₀ : ℤ) ≤ (B : ℤ) := by rw [hi₀_cast]; omega
    exact_mod_cast this
  have hi₀_D : i₀ ≤ D := le_trans hi₀_B hBD
  let pj : ℕ := j + N - m
  have hpjN : pj ≤ N := by dsimp [pj]; omega
  have hpj_ge : a' + M ≤ pj := by dsimp [a', pj]; omega
  have hpj_rot : rot pj = c j := by
    dsimp [rot]
    have hsum : m + pj = j + N := by dsimp [pj]; omega
    rw [hsum, Nat.add_mod_right]
    exact c_mod_of_le h hjN
  have hxprop_j : ∀ p q, p ≤ a' → a' + M ≤ q → q ≤ N →
      rot p = c j → rot q = c j → c j = rot a' := by
    intro p q hp _ _ hrotp _
    exfalso
    have hrot_eq : rot p = c (m + p) := by
      dsimp [rot]
      exact c_mod_of_le h (by dsimp [a'] at hp; omega)
    have hc_eq : c (m + p) = c j := hrot_eq.symm.trans hrotp
    have hmpN : m + p ≤ N := by dsimp [a'] at hp; omega
    have hlt := hjm (m + p) hmpN hc_eq
    omega
  have hsegRetract_cj : segmentRetract rot ℓ a' M (c j) =
      cutRight (contourSegment rot a' M) M (D - i₀) := by
    rw [segmentRetract_right hrot ha'M ha_rot hxprop_j hpj_ge hpjN hpj_rot]
    congr 1
    have hdiff : ℓ (rot a') - ℓ (c j) = ((D - i₀ : ℕ) : ℤ) := by
      rw [hrot_a', hca_label, hlj_val]
      have hsub : ((D - i₀ : ℕ) : ℤ) = (D : ℤ) - (i₀ : ℤ) := Nat.cast_sub hi₀_D
      rw [hsub, hi₀_cast]
      omega
    rw [hdiff, Int.toNat_natCast]
  have hsegRetract_w : segmentRetract rot ℓ a' M (vv i₂) =
      cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r := by
    by_cases hqwM : q_w ≤ a + M
    · let tw : ℕ := q_w - m
      have htw_ge : a' ≤ tw := by dsimp [a', tw]; omega
      have htw_le : tw ≤ a' + M := by dsimp [a', tw]; omega
      have hrot_tw : rot tw = vv i₂ := by
        dsimp [rot]
        have hsum : m + tw = q_w := by dsimp [tw]; omega
        rw [hsum]
        exact (c_mod_of_le h hq_wN).trans hcq_w
      have hret_in : segmentRetract rot ℓ a' M (vv i₂) =
          .inl (contourSegment rot a' M (tw - a')) := by
        have h := segmentRetract_inside rot ℓ a' M (tw - a') (by omega)
        have harg : a' + (tw - a') = tw := Nat.add_sub_of_le htw_ge
        rw [harg, hrot_tw] at h
        exact h
      have hcut_eq : cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r =
          .inl (contourSegment rot a' M (tw - a')) := by
        have hcl := cutLeft_contourSegment_eq_segmentPoint (c := rot) (ℓ := ℓ) (a := a') (M := M)
          (t := tw) (r := r) htw_ge htw_le ?_ ?_
        · rw [hcl]
          simp only [segmentPoint, htw_le, ↓reduceIte]
        · intro p hap hpt
          have hrotp : rot p = c (m + p) := by
            dsimp [rot]
            exact c_mod_of_le h (by dsimp [a'] at hap; omega)
          have hrot_tw' : rot tw = c q_w := by
            dsimp [rot]
            have hsum : m + tw = q_w := by dsimp [tw]; omega
            rw [hsum]
            exact c_mod_of_le h hq_wN
          rw [hrot_tw', hrotp, hcq_w]
          exact hq_w_min (m + p) (by dsimp [a'] at hap; omega)
            (by dsimp [tw] at hpt; omega)
        · rw [hrot_tw, hrot_a']
          exact hw_label_r
      rw [hret_in, ← hcut_eq]
    · have hqwM' : a + M < q_w := Nat.lt_of_not_ge hqwM
      let tw : ℕ := q_w - m
      have htw_ge : a' + M ≤ tw := by dsimp [a', tw]; omega
      have htwN : tw ≤ N := by dsimp [tw]; omega
      have hrot_tw : rot tw = vv i₂ := by
        dsimp [rot]
        have hsum : m + tw = q_w := by dsimp [tw]; omega
        rw [hsum]
        exact (c_mod_of_le h hq_wN).trans hcq_w
      have hxprop_w : ∀ p q, p ≤ a' → a' + M ≤ q → q ≤ N →
          rot p = vv i₂ → rot q = vv i₂ → vv i₂ = rot a' := by
        intro p q hp _ _ hrotp _
        exact (hrot_before_ne i₂ le_rfl hi₂le p hp hrotp).elim
      have hret_r : segmentRetract rot ℓ a' M (vv i₂) =
          cutRight (contourSegment rot a' M) M r := by
        rw [segmentRetract_right hrot ha'M ha_rot hxprop_w htw_ge htwN hrot_tw]
        congr 1
        have hdiff : ℓ (rot a') - ℓ (vv i₂) = (r : ℤ) := by
          rw [hrot_a']
          linarith [hw_label_r]
        rw [hdiff, Int.toNat_natCast]
      have hcut_swap : cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r =
          cutRight (contourSegment rot a' M) M r := by
        apply hseg_rot.cutLeft_eq_cutRight
        intro v
        obtain ⟨q, hqM, hqv⟩ := v.property
        have hseg0 : (ℓ ∘ Subtype.val) (contourSegment rot a' M 0) = ℓ (rot a') := by
          change ℓ ((contourSegment rot a' M 0 : {w : V // ∃ q ≤ M, rot (a' + q) = w}) : V) =
            ℓ (rot a')
          rw [coe_contourSegment rot a' (Nat.zero_le M), add_zero]
        have hle : ℓ (vv i₂) < ℓ v := by
          have hvval : ℓ v = ℓ (c (a + q)) := by
            rw [← hqv, hrot_block q hqM]
          rw [hvval]
          exact hq_w_min (a + q) (by omega) (by omega)
        rw [hseg0]
        have hleft_eq : ℓ (rot a') - (r : ℤ) = ℓ (vv i₂) := by
          rw [hrot_a', ← hw_label_r]
        rw [hleft_eq]
        exact hle
      rw [hret_r, ← hcut_swap]
  have hΦdist : (cutGraph (contourSegment rot a' M) M (ℓ ∘ Subtype.val)).dist
      (cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r)
      (cutRight (contourSegment rot a' M) M (D - i₀)) ≤
      G.dist (some (vv i₂)) (some (c j)) := by
    rw [← hsegRetract_w, ← hsegRetract_cj]
    exact le_trans hΦ_le_walk (le_of_eq hωwj_len)
  -- Step 6: the traversal property of the slice.
  have hQD : Q ≤ D := le_trans hQ_i₀ hi₀_D
  have hstep6 : ((cutGraph (contourSegment rot a' M) M (ℓ ∘ Subtype.val)).dist
      (cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r)
      (cutRight (contourSegment rot a' M) M (D - Q)) : ℤ) +
      ((i₀ - Q : ℕ) : ℤ) ≤
      ((cutGraph (contourSegment rot a' M) M (ℓ ∘ Subtype.val)).dist
      (cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r)
      (cutRight (contourSegment rot a' M) M (D - i₀)) : ℤ) + (δ : ℤ) := by
    by_cases hi_nonneg : 0 ≤ i'
    · let ip : ℕ := i'.toNat
      have hip_cast : (ip : ℤ) = i' := Int.toNat_of_nonneg hi_nonneg
      have hip_le_D : ip ≤ D := by
        have : (ip : ℤ) ≤ (D : ℤ) := by rw [hip_cast]; exact hi'_D
        exact_mod_cast this
      have hip_le_B : ip ≤ B := by
        have : (ip : ℤ) ≤ (B : ℤ) := by rw [hip_cast]; exact hi'_B
        exact_mod_cast this
      have hDsub : ((D - ip : ℕ) : ℤ) = (D : ℤ) - (ip : ℤ) := Nat.cast_sub hip_le_D
      have hr_eq : r = D - ip := by
        have : (r : ℤ) = ((D - ip : ℕ) : ℤ) := by
          rw [hr_cast, hDsub, hip_cast]
        exact_mod_cast this
      have htr := hleftTraversal_rot ip hip_le_B i₀ hQ_i₀ hi₀_B
      rw [← hr_eq] at htr
      exact_mod_cast htr
    · have hi_neg : i' < 0 := by omega
      have hD_lt_r : D < r := by
        have : (D : ℤ) < (r : ℤ) := by rw [hr_cast]; omega
        exact_mod_cast this
      have hcutswap : cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r =
          cutRight (contourSegment rot a' M) M r := by
        apply hseg_rot.cutLeft_eq_cutRight
        intro v
        obtain ⟨q, hqM, hqv⟩ := v.property
        have hseg0 : (ℓ ∘ Subtype.val) (contourSegment rot a' M 0) = ℓ (rot a') := by
          change ℓ ((contourSegment rot a' M 0 : {w : V // ∃ q ≤ M, rot (a' + q) = w}) : V) =
            ℓ (rot a')
          rw [coe_contourSegment rot a' (Nat.zero_le M), add_zero]
        have hvge : y - (A : ℤ) ≤ ℓ v := by
          have hbq := hblock_ge q hqM
          have hvval : ℓ v = L (a + q) := by
            change ℓ (v : V) = ℓ (c (a + q))
            rw [← hqv, hrot_block q hqM]
          rw [hvval]
          exact hbq
        rw [hseg0, hrot_a', hca_label]
        have hDr : (D : ℤ) < (r : ℤ) := by exact_mod_cast hD_lt_r
        have hlt1 : y - (A : ℤ) + (D : ℤ) - (r : ℤ) < y - (A : ℤ) := by omega
        exact lt_of_lt_of_le hlt1 hvge
      have hle1 : D - Q ≤ r := by omega
      have hle2 : D - i₀ ≤ r := by omega
      have hdist1 : ((cutGraph (contourSegment rot a' M) M (ℓ ∘ Subtype.val)).dist
          (cutRight (contourSegment rot a' M) M r)
          (cutRight (contourSegment rot a' M) M (D - Q)) : ℤ) =
          (r : ℤ) - ((D - Q : ℕ) : ℤ) := by
        rw [hseg_rot.dist_cutRight]
        have hle : ((D - Q : ℕ) : ℤ) ≤ (r : ℤ) := by exact_mod_cast hle1
        rw [abs_of_nonneg (by omega)]
      have hdist2 : ((cutGraph (contourSegment rot a' M) M (ℓ ∘ Subtype.val)).dist
          (cutRight (contourSegment rot a' M) M r)
          (cutRight (contourSegment rot a' M) M (D - i₀)) : ℤ) =
          (r : ℤ) - ((D - i₀ : ℕ) : ℤ) := by
        rw [hseg_rot.dist_cutRight]
        have hle : ((D - i₀ : ℕ) : ℤ) ≤ (r : ℤ) := by exact_mod_cast hle2
        rw [abs_of_nonneg (by omega)]
      have hsub1 : ((D - Q : ℕ) : ℤ) = (D : ℤ) - (Q : ℤ) := Nat.cast_sub hQD
      have hsub2 : ((D - i₀ : ℕ) : ℤ) = (D : ℤ) - (i₀ : ℤ) := Nat.cast_sub hi₀_D
      have hsub3 : ((i₀ - Q : ℕ) : ℤ) = (i₀ : ℤ) - (Q : ℤ) := Nat.cast_sub hQ_i₀
      rw [hcutswap, hdist1, hdist2, hsub1, hsub2, hsub3]
      have hδ : (0 : ℤ) ≤ (δ : ℤ) := by positivity
      omega
  -- Step 7: the first position `s₂` of the label `y - A + Q`.
  let z2 : ℤ := y - (A : ℤ) + (Q : ℤ)
  have hs₁_lab : ℓ (c s₁) = y - (ε : ℤ) := by simpa [L] using hs₁.1
  have hs₁_le_m : s₁ ≤ m := by
    by_contra hnot
    have hmlt : m < s₁ := Nat.lt_of_not_ge hnot
    have hlt := hs₁.2 m hmlt
    have hle : ℓ (c m) ≤ ℓ (c s₁) := hmin (c s₁)
    simp only at hlt
    omega
  have hs₁N : s₁ ≤ N := le_trans hs₁_le_m hm
  have hs₁_z2 : z2 ≤ ℓ (c s₁) := by
    rw [hs₁_lab]
    have hA' : (ε : ℤ) + (Q : ℤ) ≤ (A : ℤ) := by exact_mod_cast hAdm.add_low_le
    dsimp [z2]
    omega
  have hLm_le_z2 : ℓ (c m) ≤ z2 := by
    obtain ⟨p₀, hap₀, hp₀M, hLp₀⟩ := hp0_exists
    have hle := hmin (c p₀)
    have hle' : ℓ (c m) ≤ L p₀ := by simpa [L] using hle
    dsimp [z2]
    omega
  obtain ⟨r₂, hs₁r₂, hr₂m, hLr₂⟩ :=
    exists_label_between h hs₁_le_m hm hs₁_z2 hLm_le_z2
  have hz2_exists : ∃ r, L r = z2 := ⟨r₂, hLr₂⟩
  let s₂ : ℕ := Nat.find hz2_exists
  have hs₂_val : L s₂ = z2 := Nat.find_spec hz2_exists
  have hs₂_le_m : s₂ ≤ m := le_trans (Nat.find_min' hz2_exists hLr₂) hr₂m
  have hs₂N : s₂ ≤ N := le_trans hs₂_le_m hm
  have hs₂_lab : ℓ (c s₂) = z2 := hs₂_val
  have hs₁_le_s₂ : s₁ ≤ s₂ := by
    by_contra hnot
    have hlt : s₂ < s₁ := Nat.lt_of_not_ge hnot
    have h := hs₁.2 s₂ hlt
    simp only at h
    rw [hs₂_lab] at h
    omega
  have hprior : ∀ r < s₂, z2 < L r := by
    intro r hrs
    by_cases hr1 : r < s₁
    · have hlt : y - (ε : ℤ) < L r := by simpa [L] using hs₁.2 r hr1
      have hzle : z2 ≤ y - (ε : ℤ) := by
        have := hs₁_z2
        rw [hs₁_lab] at this
        exact this
      omega
    · have hs₁r : s₁ ≤ r := Nat.le_of_not_gt hr1
      by_contra hnot
      have hLr_le : L r ≤ z2 := le_of_not_gt hnot
      have hrN : r ≤ N := le_trans (le_of_lt hrs) (le_trans hs₂_le_m hm)
      obtain ⟨t, hst, htr, hLt⟩ :=
        exists_label_between h hs₁r hrN hs₁_z2 hLr_le
      have hts₂ : t < s₂ := lt_of_le_of_lt htr hrs
      exact Nat.find_min hz2_exists hts₂ hLt
  -- The rotated position of `s₂`, and its segment-time property.
  let t' : ℕ := s₂ + N - m
  have ht'_N : t' ≤ N := by dsimp [t']; omega
  have ht'_ge : a' + M ≤ t' := by dsimp [a', t']; omega
  have ht'_rot : rot t' = c s₂ := by
    dsimp [rot]
    have hsum : m + t' = s₂ + N := by dsimp [t']; omega
    rw [hsum, Nat.add_mod_right]
    exact c_mod_of_le h hs₂N
  have hsegTime_t' : IsSegmentTime rot ℓ a' M t' := by
    refine ⟨by dsimp [a', t']; omega, ?_⟩
    by_cases htle : t' ≤ a' + M
    · exact Or.inl htle
    · right
      intro p hpM hpt
      have hq_ge : a + M ≤ m + p := by dsimp [a'] at hpM; omega
      have hq_lt : m + p < s₂ + N := by dsimp [t'] at hpt; omega
      by_cases hqle : m + p ≤ N
      · have hrotp : rot p = c (m + p) := by
          dsimp [rot]
          exact c_mod_of_le h hqle
        rw [ht'_rot, hrotp, hs₂_lab]
        by_cases hqs : m + p ≤ s
        · have hle := hb.lt_label (m + p) (by simpa [ha, hM] using hq_ge) hqs
          simpa [z2, hA, hQ] using hle
        · have hle := hs.2.2 (m + p) (Nat.lt_of_not_ge hqs) hqle
          have hz_y : z2 < y := by
            have hA' : (ε : ℤ) + (Q : ℤ) ≤ (A : ℤ) := by exact_mod_cast hAdm.add_low_le
            have hε : (0 : ℤ) < (ε : ℤ) := by exact_mod_cast hy_pos
            dsimp [z2]
            omega
          have hle' : y < L (m + p) := by simpa [L] using hle
          exact lt_trans hz_y hle'
      · have hqgt : N < m + p := Nat.lt_of_not_ge hqle
        have hmod : (m + p) % N = m + p - N := by
          rw [Nat.mod_eq_sub_mod (le_of_lt hqgt)]
          exact Nat.mod_eq_of_lt (by omega)
        rw [ht'_rot]
        dsimp [rot]
        rw [hmod, hs₂_lab]
        exact hprior (m + p - N) (by omega)
  -- The segment-time property of the visit `q_w`.
  let t0 : ℕ := q_w - m
  have ht0_N : t0 ≤ N := by dsimp [t0]; omega
  have hrot_t0 : rot t0 = vv i₂ := by
    dsimp [rot, t0]
    have hsum : m + (q_w - m) = q_w := by omega
    rw [hsum]
    exact (c_mod_of_le h hq_wN).trans hcq_w
  have hsegTime_t0 : IsSegmentTime rot ℓ a' M t0 := by
    refine ⟨by dsimp [a', t0]; omega, ?_⟩
    by_cases ht0le : t0 ≤ a' + M
    · exact Or.inl ht0le
    · right
      intro p hpM hpt
      have hrotp : rot p = c (m + p) := by
        dsimp [rot]
        exact c_mod_of_le h (by dsimp [a'] at hpM; omega)
      rw [hrot_t0, hrotp]
      exact hq_w_min (m + p) (by dsimp [a'] at hpM; omega) (by dsimp [t0] at hpt; omega)
  -- Project the walk through `w` and `c s₂` onto the slice.
  have hmin_rotN : ∀ v, ℓ (rot N) ≤ ℓ v := by
    intro v
    rw [hrot.last]
    exact hmin_rot v
  have hrot_t0_cq : rot t0 = c q_w := hrot_t0.trans hcq_w.symm
  have hproj : G.dist (some (c q_w)) (some (c s₂)) ≤
      (cutGraph (contourSegment rot a' M) M (ℓ ∘ Subtype.val)).dist
        (segmentPoint rot ℓ a' M t0) (segmentPoint rot ℓ a' M t') := by
    have h := IsLabelledContour.dist_le_dist_segmentPoint hrot hN hGrot (m := N)
      le_rfl ha'M ha_rot hsegTime_t0 ht0_N hsegTime_t' ht'_N
    rwa [hrot_t0_cq, ht'_rot] at h
  have hsp_t0 : segmentPoint rot ℓ a' M t0 =
      cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r := by
    by_cases hqwM : q_w ≤ a + M
    · have ht0_ge : a' ≤ t0 := by dsimp [a', t0]; omega
      have ht0_le : t0 ≤ a' + M := by dsimp [a', t0]; omega
      have hcl := cutLeft_contourSegment_eq_segmentPoint (c := rot) (ℓ := ℓ) (a := a')
        (M := M) (t := t0) (r := r) ht0_ge ht0_le ?_ ?_
      · rw [hcl]
      · intro p hap hpt
        have hrotp : rot p = c (m + p) := by
          dsimp [rot]
          exact c_mod_of_le h (by dsimp [a'] at hap; omega)
        have hrot_t0' : rot t0 = c q_w := by
          dsimp [rot, t0]
          have hsum : m + (q_w - m) = q_w := by omega
          rw [hsum]
          exact c_mod_of_le h hq_wN
        rw [hrot_t0', hrotp, hcq_w]
        exact hq_w_min (m + p) (by dsimp [a'] at hap; omega)
          (by dsimp [t0] at hpt; omega)
      · rw [hrot_t0, hrot_a']
        exact hw_label_r
    · have ht0_gt : a' + M < t0 := by dsimp [a', t0]; omega
      have hsp : segmentPoint rot ℓ a' M t0 =
          cutRight (contourSegment rot a' M) M (ℓ (rot a') - ℓ (vv i₂)).toNat := by
        simp only [segmentPoint, not_le.mpr ht0_gt, ↓reduceIte]
        rw [hrot_t0]
      have hdiff : (ℓ (rot a') - ℓ (vv i₂)).toNat = r := by
        have h1 : ℓ (rot a') - ℓ (vv i₂) = (r : ℤ) := by
          rw [hrot_a']
          linarith [hw_label_r]
        rw [h1, Int.toNat_natCast]
      have hcutswap : cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r =
          cutRight (contourSegment rot a' M) M r := by
        apply hseg_rot.cutLeft_eq_cutRight
        intro v
        obtain ⟨q, hqM, hqv⟩ := v.property
        have hseg0 : (ℓ ∘ Subtype.val) (contourSegment rot a' M 0) = ℓ (rot a') := by
          change ℓ ((contourSegment rot a' M 0 : {w : V // ∃ q ≤ M, rot (a' + q) = w}) : V) =
            ℓ (rot a')
          rw [coe_contourSegment rot a' (Nat.zero_le M), add_zero]
        have hle : ℓ (vv i₂) < ℓ v := by
          have hvval : ℓ v = ℓ (c (a + q)) := by
            rw [← hqv, hrot_block q hqM]
          rw [hvval]
          exact hq_w_min (a + q) (by omega) (by omega)
        rw [hseg0]
        have hleft_eq : ℓ (rot a') - (r : ℤ) = ℓ (vv i₂) := by
          rw [hrot_a', ← hw_label_r]
        rw [hleft_eq]
        exact hle
      rw [hsp, hdiff, ← hcutswap]
  have hsp_t' : segmentPoint rot ℓ a' M t' =
      cutRight (contourSegment rot a' M) M (D - Q) := by
    have hcl := cutRight_contourSegment_eq_segmentPoint (c := rot) (ℓ := ℓ) (a := a')
      (M := M) (t := t') (r := D - Q) ha_rot ht'_ge ?_ ?_
    · exact hcl.symm
    · intro p hpM hpt
      have hgt : a' + M < t' := lt_of_le_of_lt hpM hpt
      have hnot : ¬ t' ≤ a' + M := by omega
      rcases hsegTime_t'.2 with hle | hright
      · exact False.elim (hnot hle)
      · exact hright p hpM hpt
    · have hts_lab : ℓ (rot t') = z2 := by rw [ht'_rot]; exact hs₂_lab
      have hra_lab : ℓ (rot a') = y - (A : ℤ) + (D : ℤ) := by
        rw [hrot_a']
        exact hca_label
      rw [hts_lab, hra_lab]
      have hsub : ((D - Q : ℕ) : ℤ) = (D : ℤ) - (Q : ℤ) := Nat.cast_sub hQD
      rw [hsub]
      dsimp [z2]
      omega
  have hproj' : G.dist (some (vv i₂)) (some (c s₂)) ≤
      (cutGraph (contourSegment rot a' M) M (ℓ ∘ Subtype.val)).dist
        (cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r)
        (cutRight (contourSegment rot a' M) M (D - Q)) := by
    have h := hproj
    rw [hcq_w, hsp_t0, hsp_t'] at h
    exact h
  -- Combine Steps 5, 6 and 7.
  let D0 : ℕ := (cutGraph (contourSegment rot a' M) M (ℓ ∘ Subtype.val)).dist
    (cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r)
    (cutRight (contourSegment rot a' M) M (D - Q))
  let D1 : ℕ := (cutGraph (contourSegment rot a' M) M (ℓ ∘ Subtype.val)).dist
    (cutLeft (contourSegment rot a' M) M (ℓ ∘ Subtype.val) r)
    (cutRight (contourSegment rot a' M) M (D - i₀))
  have hWs_le : (G.dist (some (vv i₂)) (some (c s₂)) : ℤ) + ((i₀ - Q : ℕ) : ℤ) ≤
      (G.dist (some (vv i₂)) (some (c j)) : ℤ) + (δ : ℤ) := by
    have h1 : (G.dist (some (vv i₂)) (some (c s₂)) : ℤ) ≤ (D0 : ℤ) := by
      exact_mod_cast hproj'
    have h2 : (D0 : ℤ) + ((i₀ - Q : ℕ) : ℤ) ≤ (D1 : ℤ) + (δ : ℤ) := by
      simpa [D0, D1] using hstep6
    have h3 : (D1 : ℤ) ≤ (G.dist (some (vv i₂)) (some (c j)) : ℤ) := by
      exact_mod_cast hΦdist
    omega
  have hi0Q_cast : ((i₀ - Q : ℕ) : ℤ) = (A : ℤ) + (y' - y) - (Q : ℤ) := by
    rw [Nat.cast_sub hQ_i₀, hi₀_cast]
  have hdist_s12 : (G.dist (some (c s₁)) (some (c s₂)) : ℤ) =
      (A : ℤ) - (Q : ℤ) - (ε : ℤ) := by
    have h := IsCyclicCornerGraph.dist_eq_sub h hG (p := s₁) (j := s₂)
      hs₁_le_s₂ hs₂N (fun r _ hr2 => by simpa [L, hs₂_lab] using hprior r hr2)
    rw [h, hs₁_lab, hs₂_lab]
    dsimp [z2]
    omega
  have hconn : G.Connected := IsCyclicCornerGraph.connected_of_pos h hN hG
  have htri_w : (G.dist (some (vv i₂)) (some (c s₁)) : ℤ) ≤
      (G.dist (some (vv i₂)) (some (c s₂)) : ℤ) +
        ((A : ℤ) - (Q : ℤ) - (ε : ℤ)) := by
    have htri_nat := hconn.dist_triangle (u := some (vv i₂)) (v := some (c s₂))
      (w := some (c s₁))
    rw [SimpleGraph.dist_comm (u := some (c s₂)) (v := some (c s₁))] at htri_nat
    have hcast : ((G.dist (some (vv i₂)) (some (c s₁)) : ℕ) : ℤ) ≤
        ((G.dist (some (vv i₂)) (some (c s₂)) : ℕ) : ℤ) +
          ((G.dist (some (c s₁)) (some (c s₂)) : ℕ) : ℤ) := by
      exact_mod_cast htri_nat
    rw [hdist_s12] at hcast
    exact hcast
  have hw_final : (G.dist (some (vv i₂)) (some (c s₁)) : ℤ) + (ε : ℤ) + (y' - y) ≤
      (G.dist (some (vv i₂)) (some (c j)) : ℤ) + (δ : ℤ) := by
    rw [hi0Q_cast] at hWs_le
    linarith [htri_w, hWs_le]
  -- Add the geodesic prefix from `z` to `w`.
  have hsum_zwj_nat : G.dist (some z) (some (c j)) =
      G.dist (some z) (some (vv i₂)) + G.dist (some (vv i₂)) (some (c j)) := by
    have hωdist : G.dist (some z) (some (c j)) = ω.length + 1 := by
      have : (G.dist (some z) (some (c j)) : ℤ) = (ω.length : ℤ) + 1 := hω.symm
      exact_mod_cast this
    have hPgeo_len : Pgeo.length = ω.length + 1 := by
      simp [Pgeo, SimpleGraph.Walk.length_append]
    rw [hωdist, hdist_zw, hdist_wj, hPgeo_len]
    omega
  have hsum_zwj_int : (G.dist (some z) (some (c j)) : ℤ) =
      (G.dist (some z) (some (vv i₂)) : ℤ) +
        (G.dist (some (vv i₂)) (some (c j)) : ℤ) := by
    exact_mod_cast hsum_zwj_nat
  have htri_z : (G.dist (some z) (some (c s₁)) : ℤ) ≤
      (G.dist (some z) (some (vv i₂)) : ℤ) +
        (G.dist (some (vv i₂)) (some (c s₁)) : ℤ) := by
    have htri_nat := hconn.dist_triangle (u := some z) (v := some (vv i₂))
      (w := some (c s₁))
    exact_mod_cast htri_nat
  linarith [htri_z, hw_final, hsum_zwj_int]

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.SliceTraversal
public import BrownianMap.Quadrangulations.ContourBlock
public import BrownianMap.Quadrangulations.CutGraphDistance
public import BrownianMap.Quadrangulations.CutGraphTraversal
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith

/-!
# Composite slices

Traversal properties of the cut graph of a composite slice of a labelled contour.
-/

@[expose] public section
namespace BrownianMap

variable {V : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}

private lemma exists_label_eq_between (h : IsLabelledContour c N ℓ) {p q : ℕ}
    (hpq : p ≤ q) (hqN : q ≤ N) {L : ℤ}
    (hp : L ≤ ℓ (c p)) (hq : ℓ (c q) ≤ L) :
    ∃ r, p ≤ r ∧ r ≤ q ∧ ℓ (c r) = L := by
  induction q with
  | zero =>
      have hp0 : p = 0 := by omega
      subst p
      exact ⟨0, le_rfl, le_rfl, le_antisymm hq hp⟩
  | succ q ih =>
      by_cases hqp : p = q + 1
      · subst p
        exact ⟨q + 1, le_rfl, le_rfl, le_antisymm hq hp⟩
      · have hpq' : p ≤ q := by omega
        by_cases hprev : ℓ (c q) ≤ L
        · obtain ⟨r, hrp, hrq, hlab⟩ := ih hpq' (by omega) hprev
          exact ⟨r, hrp, by omega, hlab⟩
        · have hqle : L < ℓ (c q) := lt_of_not_ge hprev
          have hstep := abs_le.mp (h.abs_sub_le q (by omega))
          have hge : L ≤ ℓ (c (q + 1)) := by omega
          exact ⟨q + 1, by omega, le_rfl, le_antisymm hq hge⟩

private noncomputable def afterHit (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (p : ℕ) (q : ℤ) : ℕ :=
  sInf {k | p ≤ k ∧ cutLabelAt c N ℓ k ≤ q}

private lemma afterHit_nonempty (h : IsLabelledContour c N ℓ) (p : ℕ) (q : ℤ) :
    ({k : ℕ | p ≤ k ∧ cutLabelAt c N ℓ k ≤ q}).Nonempty := by
  refine ⟨p + N + (ℓ (c 0) - q).toNat, ?_, ?_⟩
  · omega
  · have heq : p + N + (ℓ (c 0) - q).toNat = N + (p + (ℓ (c 0) - q).toNat) := by omega
    rw [heq, h.cutLabelAt_add]
    have h1 : ℓ (c 0) - q ≤ ((ℓ (c 0) - q).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((p + (ℓ (c 0) - q).toNat : ℕ) : ℤ) =
        (p : ℤ) + ((ℓ (c 0) - q).toNat : ℤ) := by push_cast; rfl
    omega

private lemma afterHit_mem (h : IsLabelledContour c N ℓ) (p : ℕ) (q : ℤ) :
    p ≤ afterHit c N ℓ p q ∧ cutLabelAt c N ℓ (afterHit c N ℓ p q) ≤ q :=
  Nat.sInf_mem (afterHit_nonempty h p q)

private lemma afterHit_le (_h : IsLabelledContour c N ℓ) {p k : ℕ} {q : ℤ}
    (hp : p ≤ k) (hk : cutLabelAt c N ℓ k ≤ q) : afterHit c N ℓ p q ≤ k :=
  Nat.sInf_le ⟨hp, hk⟩

private lemma afterHit_lt_label (_h : IsLabelledContour c N ℓ) {p k : ℕ} {q : ℤ}
    (hp : p ≤ k) (hk : k < afterHit c N ℓ p q) : q < cutLabelAt c N ℓ k := by
  exact not_le.mp fun hle => Nat.notMem_of_lt_sInf hk ⟨hp, hle⟩

private lemma afterHit_label (h : IsLabelledContour c N ℓ) {p : ℕ} {q : ℤ}
    (hq : q ≤ cutLabelAt c N ℓ p) : cutLabelAt c N ℓ (afterHit c N ℓ p q) = q := by
  obtain ⟨hp, hmem⟩ := afterHit_mem h p q
  rcases eq_or_lt_of_le hp with heq | hlt
  · rw [← heq] at hmem ⊢
    exact le_antisymm hmem hq
  · have hpred : p ≤ afterHit c N ℓ p q - 1 := by omega
    have hgt : q < cutLabelAt c N ℓ (afterHit c N ℓ p q - 1) :=
      afterHit_lt_label h (p := p) (k := afterHit c N ℓ p q - 1) (q := q) hpred (by omega)
    have hstep := h.sub_one_le_cutLabelAt (afterHit c N ℓ p q - 1)
    have hsucc : afterHit c N ℓ p q - 1 + 1 = afterHit c N ℓ p q := by omega
    rw [hsucc] at hstep
    omega

private lemma afterHit_eq_sInf (h : IsLabelledContour c N ℓ) {p : ℕ} {q : ℤ}
    (hq : q ≤ cutLabelAt c N ℓ p) :
    afterHit c N ℓ p q = sInf {k | p ≤ k ∧ cutLabelAt c N ℓ k = q} := by
  have hmem : p ≤ afterHit c N ℓ p q ∧ cutLabelAt c N ℓ (afterHit c N ℓ p q) = q :=
    ⟨(afterHit_mem h p q).1, afterHit_label h hq⟩
  have hne : {k | p ≤ k ∧ cutLabelAt c N ℓ k = q}.Nonempty := ⟨_, hmem⟩
  apply le_antisymm
  · obtain ⟨hp, hk⟩ := Nat.sInf_mem hne
    exact afterHit_le h hp hk.le
  · exact Nat.sInf_le hmem

private noncomputable def afterPosN (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (M a r : ℕ) : ℕ :=
  sInf {p | a + M ≤ p ∧ cutLabelAt c N ℓ p = ℓ (c (a + M)) - r}

private lemma afterPosN_eq (h : IsLabelledContour c N ℓ) {M a : ℕ} (hN : a + M ≤ N) (r : ℕ) :
    afterPosN c N ℓ M a r = afterHit c N ℓ (a + M) (ℓ (c (a + M)) - r) := by
  have hqle : ℓ (c (a + M)) - r ≤ cutLabelAt c N ℓ (a + M) := by
    rw [cutLabelAt_of_le c N ℓ hN]
    omega
  rw [afterHit_eq_sInf h hqle]
  rfl

private lemma afterPosN_zero (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (M a : ℕ) (hN : a + M ≤ N) :
    afterPosN c N ℓ M a 0 = a + M := by
  have hmem : a + M ∈ {p | a + M ≤ p ∧
      cutLabelAt c N ℓ p = ℓ (c (a + M)) - (0 : ℕ)} := by
    refine ⟨le_rfl, ?_⟩
    rw [cutLabelAt_of_le c N ℓ hN]
    simp
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · refine le_csInf ⟨a + M, hmem⟩ ?_
    intro b hb
    exact hb.1

private lemma blockMap_cutRight {W : Type*} {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (hf : IsContourBlock c N c' M a f) (r : ℕ) :
    blockMap c N ℓ M a f (cutRight c' M r) = cutVertex c N (afterPosN c N ℓ M a r) := by
  cases r with
  | zero =>
      rw [cutRight_zero, afterPosN_zero c N ℓ M a hf.add_le]
      change (.inl (f (c' M)) : V ⊕ ℕ) = cutVertex c N (a + M)
      rw [cutVertex_of_le c N hf.add_le, hf.apply_add M le_rfl]
  | succ r =>
      rw [cutRight_add_one]
      change cutVertex c N (sInf {p | a + M ≤ p ∧
        cutLabelAt c N ℓ p = ℓ (c (a + M)) - (r : ℤ) - 1}) =
        cutVertex c N (afterPosN c N ℓ M a (r + 1))
      congr 2
      dsimp [afterPosN]
      congr 1
      ext p
      constructor <;> intro hp <;> refine ⟨hp.1, ?_⟩ <;> omega

private lemma blockMap_cutLeft_eq {W : Type*} {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (_h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (_h' : IsLabelledContour c' M (ℓ ∘ f)) {L : ℤ}
    (hL : ∀ p < a, L < ℓ (c p))
    (hblock : ∃ q ≤ M, (ℓ ∘ f) (c' q) = L)
    (r r' : ℕ) (hr : ℓ (c 0) - r = L) (hr' : (ℓ ∘ f) (c' 0) - r' = L) :
    blockMap c N ℓ M a f (cutLeft c' M (ℓ ∘ f) r') = cutLeft c N ℓ r := by
  let S : Set ℕ := {p | cutLabelAt c N ℓ p = L}
  let S' : Set ℕ := {q | cutLabelAt c' M (ℓ ∘ f) q = L}
  have hq_mem : ∀ {q : ℕ}, q ≤ M → (ℓ ∘ f) (c' q) = L → q ∈ S' := by
    intro q hqM hqL
    show cutLabelAt c' M (ℓ ∘ f) q = L
    rw [cutLabelAt_of_le c' M (ℓ ∘ f) hqM]
    exact hqL
  have hS'non : S'.Nonempty := by
    obtain ⟨q, hqM, hqL⟩ := hblock
    exact ⟨q, hq_mem hqM hqL⟩
  set q₀ := sInf S' with hq₀
  have hq₀mem : q₀ ∈ S' := Nat.sInf_mem hS'non
  have hq₀M : q₀ ≤ M := by
    obtain ⟨q, hqM, hqL⟩ := hblock
    exact (Nat.sInf_le (hq_mem hqM hqL)).trans hqM
  have hq₀label_l : (ℓ ∘ f) (c' q₀) = L := by
    rw [← cutLabelAt_of_le c' M (ℓ ∘ f) hq₀M]
    exact hq₀mem
  have hS_eq : {p | cutLabelAt c N ℓ p = ℓ (c 0) - r} = S := by
    rw [hr]
  have hS'_eq : {q | cutLabelAt c' M (ℓ ∘ f) q = (ℓ ∘ f) (c' 0) - r'} = S' := by
    rw [hr']
  have hcut' : cutLeft c' M (ℓ ∘ f) r' = cutVertex c' M q₀ := by
    unfold cutLeft
    rw [hS'_eq]
  have hcut : cutLeft c N ℓ r = cutVertex c N (sInf S) := by
    unfold cutLeft
    rw [hS_eq]
  rw [hcut', hcut]
  have hq₀inl : cutVertex c' M q₀ = .inl (c' q₀) := cutVertex_of_le c' M hq₀M
  rw [hq₀inl]
  change (.inl (f (c' q₀)) : V ⊕ ℕ) = cutVertex c N (sInf S)
  have haq0_in : a + q₀ ∈ S := by
    show cutLabelAt c N ℓ (a + q₀) = L
    rw [cutLabelAt_of_le c N ℓ (by have := hf.add_le; omega), hf.apply_add q₀ hq₀M]
    exact hq₀label_l
  have hsInf : sInf S = a + q₀ := by
    apply le_antisymm
    · exact Nat.sInf_le haq0_in
    · refine le_csInf ⟨a + q₀, haq0_in⟩ ?_
      intro p hp
      have hpS : cutLabelAt c N ℓ p = L := hp
      have hpa : a ≤ p := by
        by_contra hnot
        have hlt : p < a := lt_of_not_ge hnot
        have hpN : p ≤ N := by have := hf.add_le; omega
        have hpL : ℓ (c p) = L := by
          rw [← cutLabelAt_of_le c N ℓ hpN]
          exact hpS
        have := hL p hlt
        omega
      by_cases hpM : p ≤ a + M
      · let q := p - a
        have hqM : q ≤ M := by dsimp [q]; omega
        have hqp : a + q = p := by dsimp [q]; omega
        have hqS' : q ∈ S' := by
          apply hq_mem hqM
          have hcomp : (ℓ ∘ f) (c' q) = ℓ (c (a + q)) := by
            rw [hf.apply_add q hqM]
            rfl
          rw [hcomp, hqp, ← cutLabelAt_of_le c N ℓ (by have := hf.add_le; omega)]
          exact hpS
        have := Nat.sInf_le hqS'
        omega
      · omega
  rw [hsInf, cutVertex_of_le c N (by have := hf.add_le; omega), hf.apply_add q₀ hq₀M]

private lemma isDepth_le {c : ℕ → V} {μ : ℕ} (hμ : IsDepth c ℓ μ) (v : V) :
    ℓ (c 0) - μ ≤ ℓ v :=
  hμ.2 ⟨v, rfl⟩

private lemma exists_min_label {c : ℕ → V} {μ : ℕ} (hμ : IsDepth c ℓ μ) :
    ∃ w : V, ℓ w = ℓ (c 0) - μ ∧ ∀ v, ℓ w ≤ ℓ v := by
  obtain ⟨w, hw⟩ := hμ.1
  exact ⟨w, hw, fun v => by rw [hw]; exact hμ.2 ⟨v, rfl⟩⟩

private lemma dist_to_minus_one (h : IsLabelledContour c N ℓ) {μ : ℕ} (hμ : IsDepth c ℓ μ)
    {x : V ⊕ ℕ} (hu : -1 ≤ cutLabel c ℓ x - (ℓ (c 0) - μ)) :
    (((cutGraph c N ℓ).dist x (cutRight c N (μ + 1)) : ℕ) : ℤ) =
      cutLabel c ℓ x - (ℓ (c 0) - μ) + 1 := by
  obtain ⟨w, hw_label, hw_min⟩ := exists_min_label hμ
  cases x with
  | inl v =>
      have hr : ℓ (c 0) - ((μ + 1 : ℕ) : ℤ) = ℓ w - 1 := by
        rw [hw_label]
        push_cast
        omega
      have hd := h.dist_cutRight_of_isLeast hw_min hr v
      rw [cutLabel_inl]
      rw [hw_label] at hd
      rw [hd]
  | inr r =>
      have hx : (.inr r : V ⊕ ℕ) = cutRight c N (r + 1) := (cutRight_add_one c N r).symm
      rw [hx, h.dist_cutRight (r + 1) (μ + 1)]
      rw [cutRight_add_one c N r, cutLabel_inr]
      rw [cutLabel_inr] at hu
      have hrle : (r : ℤ) ≤ μ := by omega
      push_cast
      have hcast : ((r : ℤ) + 1 - ((μ : ℤ) + 1)) = (r : ℤ) - μ := by omega
      rw [hcast, abs_of_nonpos (by omega : (r : ℤ) - μ ≤ 0)]
      omega

private lemma dist_upper_of_heights (h : IsLabelledContour c N ℓ) {μ : ℕ} (hμ : IsDepth c ℓ μ)
    {x y : V ⊕ ℕ}
    (hx : -1 ≤ cutLabel c ℓ x - (ℓ (c 0) - μ))
    (hy : -1 ≤ cutLabel c ℓ y - (ℓ (c 0) - μ)) :
    (((cutGraph c N ℓ).dist x y : ℕ) : ℤ) ≤
      (cutLabel c ℓ x - (ℓ (c 0) - μ)) + (cutLabel c ℓ y - (ℓ (c 0) - μ)) + 2 := by
  let z := cutRight c N (μ + 1)
  have htri : (((cutGraph c N ℓ).dist x y : ℕ) : ℤ) ≤
      (((cutGraph c N ℓ).dist x z : ℕ) : ℤ) +
        (((cutGraph c N ℓ).dist z y : ℕ) : ℤ) := by
    exact_mod_cast h.connected_cutGraph.dist_triangle
  have hxz := dist_to_minus_one h hμ hx
  have hzy := dist_to_minus_one h hμ hy
  rw [SimpleGraph.dist_comm] at hzy
  rw [hxz, hzy] at htri
  linarith

private lemma cutLabel_cutRight (h : IsLabelledContour c N ℓ) (r : ℕ) :
    cutLabel c ℓ (cutRight c N r) = ℓ (c 0) - r := by
  simpa [cutRight, cutLabelAt] using h.cutLabelAt_add r

private lemma geodesic_height_bounds (h : IsLabelledContour c N ℓ) {μ : ℕ}
    {x0 x1 : V ⊕ ℕ} {i' i : ℕ}
    (h0 : cutLabel c ℓ x0 - (ℓ (c 0) - μ) = (i' : ℤ))
    (h1 : cutLabel c ℓ x1 - (ℓ (c 0) - μ) = (i : ℤ))
    (hle : (((cutGraph c N ℓ).dist x0 x1 : ℕ) : ℤ) ≤ (i' : ℤ) + i + 2)
    (ω : (cutGraph c N ℓ).Walk x0 x1)
    (hω : ω.length = (cutGraph c N ℓ).dist x0 x1) {t : ℕ} (ht : t ≤ ω.length) :
    -1 ≤ cutLabel c ℓ (ω.getVert t) - (ℓ (c 0) - μ) ∧
      cutLabel c ℓ (ω.getVert t) - (ℓ (c 0) - μ) ≤ (i : ℤ) + i' + 1 := by
  classical
  let hh : ℤ := cutLabel c ℓ (ω.getVert t) - (ℓ (c 0) - μ)
  have hpref : (ω.take t).length = (cutGraph c N ℓ).dist x0 (ω.getVert t) :=
    SimpleGraph.length_eq_dist_of_subwalk hω (SimpleGraph.Walk.isSubwalk_take ω t)
  have hdrop : (ω.drop t).length = (cutGraph c N ℓ).dist (ω.getVert t) x1 :=
    SimpleGraph.length_eq_dist_of_subwalk hω (SimpleGraph.Walk.isSubwalk_drop ω t)
  have hd_take : (cutGraph c N ℓ).dist x0 (ω.getVert t) = t := by
    rw [← hpref, SimpleGraph.Walk.take_length, min_eq_left ht]
  have hd_drop : (cutGraph c N ℓ).dist (ω.getVert t) x1 = ω.length - t := by
    rw [← hdrop, SimpleGraph.Walk.drop_length]
  have habs0 := h.abs_cutLabel_sub_le_dist x0 (ω.getVert t)
  rw [hd_take] at habs0
  have hlab0 : cutLabel c ℓ x0 - cutLabel c ℓ (ω.getVert t) = (i' : ℤ) - hh := by
    dsimp [hh]; omega
  rw [hlab0] at habs0
  have hlow1 : (i' : ℤ) - hh ≤ t := by
    have := le_abs_self ((i' : ℤ) - hh)
    omega
  have hup1 : hh - (i' : ℤ) ≤ t := by
    have htmp : |hh - (i' : ℤ)| ≤ t := by
      rw [abs_sub_comm] at habs0
      exact habs0
    have := le_abs_self (hh - (i' : ℤ))
    omega
  have habs1 := h.abs_cutLabel_sub_le_dist (ω.getVert t) x1
  rw [hd_drop] at habs1
  have hlab1 : cutLabel c ℓ (ω.getVert t) - cutLabel c ℓ x1 = hh - (i : ℤ) := by
    dsimp [hh]; omega
  rw [hlab1] at habs1
  have hlow2 : (i : ℤ) - hh ≤ ((ω.length - t : ℕ) : ℤ) := by
    have hneg : -((hh - (i : ℤ))) ≤ |hh - (i : ℤ)| := neg_le_abs _
    have hle_abs : |hh - (i : ℤ)| ≤ ((ω.length - t : ℕ) : ℤ) := habs1
    omega
  have hup2 : hh - (i : ℤ) ≤ ((ω.length - t : ℕ) : ℤ) := by
    have := le_abs_self (hh - (i : ℤ))
    omega
  have hlen_cast : (ω.length : ℤ) = (t : ℤ) + ((ω.length - t : ℕ) : ℤ) := by
    have hcast_nat : ω.length = t + (ω.length - t) := (Nat.add_sub_of_le ht).symm
    calc
      (ω.length : ℤ) = ((t + (ω.length - t) : ℕ) : ℤ) := by exact_mod_cast hcast_nat
      _ = (t : ℤ) + ((ω.length - t : ℕ) : ℤ) := by push_cast; rfl
  have hd_le : (ω.length : ℤ) ≤ (i' : ℤ) + i + 2 := by
    rw [hω]; exact hle
  constructor
  · change -1 ≤ hh
    linarith
  · change hh ≤ (i : ℤ) + i' + 1
    linarith

private lemma exists_label_of_depth {W : Type*} {c' : ℕ → W} {M μ' : ℕ} {ℓ' : W → ℤ}
    (h' : IsLabelledContour c' M ℓ') (hμ' : IsDepth c' ℓ' μ') {t : ℕ} (ht : t ≤ μ') :
    ∃ q ≤ M, ℓ' (c' q) = ℓ' (c' 0) - μ' + t := by
  obtain ⟨w, hw_label, hw_min⟩ := exists_min_label hμ'
  obtain ⟨q, hqM, hq⟩ := h'.exists_eq w
  have hq_label : ℓ' (c' q) = ℓ' (c' 0) - μ' := by
    rw [hq, hw_label]
  have hLle : ℓ' (c' 0) - μ' + t ≤ ℓ' (c' 0) := by
    have hcast : (t : ℤ) ≤ μ' := by exact_mod_cast ht
    omega
  have hLge : ℓ' (c' q) ≤ ℓ' (c' 0) - μ' + t := by omega
  obtain ⟨r, -, hqr, hlab⟩ := exists_label_eq_between h' (Nat.zero_le q) hqM
    (p := 0) (q := q) (L := ℓ' (c' 0) - μ' + t) hLle hLge
  exact ⟨r, hqr.trans hqM, hlab⟩

private lemma blockMap_new {W : Type*} {c' : ℕ → W} {M a μ₀ e μ : ℕ} {f : W → V}
    (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f))
    (he : (ℓ ∘ f) (c' 0) - μ₀ = ℓ (c 0) - μ + e)
    {s r : ℕ} (hr : r = e + μ₀ + s - μ) (hμle : μ ≤ e + μ₀ + s)
    (hhigh : ∀ p, a + M ≤ p → p ≤ N → ℓ (c 0) - (s + 1) < ℓ (c p)) :
    blockMap c N ℓ M a f (.inr r) = (.inr s : V ⊕ ℕ) := by
  have hroot : ℓ (c (a + M)) = ℓ (f (c' 0)) := by
    rw [hf.apply_add M le_rfl, h'.last]
  have hroot' : ℓ (f (c' 0)) = ℓ (c (a + M)) := hroot.symm
  have hre : r = e + μ₀ + s - μ := hr
  have htarget : ℓ (c (a + M)) - (r : ℤ) - 1 = ℓ (c 0) - (s + 1) := by
    have hhe : ℓ (f (c' 0)) - (μ₀ : ℤ) = ℓ (c 0) - μ + e := by
      simpa [Function.comp_apply] using he
    rw [← hroot] at hhe
    have hcast : (r : ℤ) = (e : ℤ) + μ₀ + s - μ := by
      rw [hre, Nat.cast_sub hμle]
      push_cast
      omega
    omega
  have hmem : N + (s + 1) ∈ {p | a + M ≤ p ∧
      cutLabelAt c N ℓ p = ℓ (c (a + M)) - (r : ℤ) - 1} := by
    refine ⟨by have := hf.add_le; omega, ?_⟩
    rw [h.cutLabelAt_add (s + 1), htarget]
    push_cast
    rfl
  have hsInf : sInf {p | a + M ≤ p ∧
      cutLabelAt c N ℓ p = ℓ (c (a + M)) - (r : ℤ) - 1} = N + (s + 1) := by
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · refine le_csInf ⟨N + (s + 1), hmem⟩ ?_
      intro p hp
      have hpge : a + M ≤ p := hp.1
      have hplab : cutLabelAt c N ℓ p = ℓ (c 0) - (s + 1) := by
        rw [hp.2, htarget]
      by_cases hpN : p ≤ N
      · exfalso
        have hlabp : ℓ (c p) = ℓ (c 0) - (s + 1) := by
          rw [← cutLabelAt_of_le c N ℓ hpN]
          exact hplab
        have := hhigh p hpge hpN
        omega
      · have hpgt : N < p := Nat.lt_of_not_ge hpN
        obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le hpgt.le
        have hr'pos : 1 ≤ r' := by omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show r' ≠ 0 by omega)
        have hpos_eq : N + (t + 1) = p := by omega
        have hlab := h.cutLabelAt_add (t + 1)
        rw [hpos_eq, hplab] at hlab
        have hteq : t + 1 = s + 1 := by
          omega
        omega
  have hcr : cutRight c' M (r + 1) = (.inr r : W ⊕ ℕ) := cutRight_add_one c' M r
  rw [← hcr, blockMap_cutRight (ℓ := ℓ) hf]
  unfold afterPosN
  have hset : {p | a + M ≤ p ∧
      cutLabelAt c N ℓ p = ℓ (c (a + M)) - ((r + 1 : ℕ) : ℤ)} =
      {p | a + M ≤ p ∧ cutLabelAt c N ℓ p = ℓ (c (a + M)) - (r : ℤ) - 1} := by
    ext p
    constructor
    · rintro ⟨hp1, hp2⟩
      refine ⟨hp1, ?_⟩
      have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
      rw [hcast] at hp2
      linarith
    · rintro ⟨hp1, hp2⟩
      refine ⟨hp1, ?_⟩
      have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
      rw [hcast]
      linarith
  rw [hset, hsInf]
  simpa [Nat.add_assoc] using cutVertex_add_add_one c N s

private lemma blockMap_cutRight_eq_tail {W : Type*} {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f) (r t : ℕ)
    (hL : ℓ (c (a + M)) - r = ℓ (c 0) - t)
    (hhigh : ∀ p, a + M ≤ p → p ≤ N → ℓ (c 0) - t < ℓ (c p)) :
    blockMap c N ℓ M a f (cutRight c' M r) = cutRight c N t := by
  rw [blockMap_cutRight (ℓ := ℓ) hf, cutRight]
  unfold afterPosN
  have hmem : N + t ∈ {p | a + M ≤ p ∧
      cutLabelAt c N ℓ p = ℓ (c (a + M)) - r} := by
    refine ⟨by have := hf.add_le; omega, ?_⟩
    rw [h.cutLabelAt_add t, hL]
  have hsInf : sInf {p | a + M ≤ p ∧
      cutLabelAt c N ℓ p = ℓ (c (a + M)) - r} = N + t := by
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · refine le_csInf ⟨N + t, hmem⟩ ?_
      intro p hp
      have hplab : cutLabelAt c N ℓ p = ℓ (c 0) - t := by
        rw [hp.2, hL]
      by_cases hpN : p ≤ N
      · exfalso
        have hlabp : ℓ (c p) = ℓ (c 0) - t := by
          rw [← cutLabelAt_of_le c N ℓ hpN]
          exact hplab
        have := hhigh p hp.1 hpN
        omega
      · have hpgt : N < p := Nat.lt_of_not_ge hpN
        obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le hpgt.le
        have hs'pos : 1 ≤ s' := by omega
        have hlab := h.cutLabelAt_add s'
        rw [← hs', hplab] at hlab
        have hseq : s' = t := by
          omega
        omega
  rw [hsInf]

private lemma blockMap_right_to_cutRight {W : Type*} {c' : ℕ → W} {M a μ₀ e μ : ℕ}
    {f : W → V} (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f))
    (he : (ℓ ∘ f) (c' 0) - μ₀ = ℓ (c 0) - μ + e)
    {j : ℕ} (hej : e ≤ j) (hjμ₀ : j ≤ e + μ₀) (hjμ : j ≤ μ)
    (hhigh : ∀ p, a + M ≤ p → p ≤ N → ℓ (c 0) - μ + j < ℓ (c p)) :
    blockMap c N ℓ M a f (cutRight c' M (μ₀ - (j - e))) = cutRight c N (μ - j) := by
  have hroot : ℓ (c (a + M)) = ℓ (f (c' 0)) := by
    rw [hf.apply_add M le_rfl, h'.last]
  have hhe : ℓ (f (c' 0)) - (μ₀ : ℤ) = ℓ (c 0) - μ + e := by
    simpa [Function.comp_apply] using he
  have hsub1 : ((μ₀ - (j - e) : ℕ) : ℤ) = (μ₀ : ℤ) - ((j - e : ℕ) : ℤ) :=
    Nat.cast_sub (by omega : j - e ≤ μ₀)
  have hsub2 : ((j - e : ℕ) : ℤ) = (j : ℤ) - e := Nat.cast_sub hej
  have hsub3 : ((μ - j : ℕ) : ℤ) = (μ : ℤ) - j := Nat.cast_sub hjμ
  have hL : ℓ (c (a + M)) - ((μ₀ - (j - e) : ℕ) : ℤ) =
      ℓ (c 0) - ((μ - j : ℕ) : ℤ) := by
    rw [hroot, hsub1, hsub2, hsub3]
    omega
  have hhigh' : ∀ p, a + M ≤ p → p ≤ N → ℓ (c 0) - ((μ - j : ℕ) : ℤ) < ℓ (c p) := by
    intro p hp1 hp2
    rw [hsub3]
    have := hhigh p hp1 hp2
    omega
  exact blockMap_cutRight_eq_tail h hf (μ₀ - (j - e)) (μ - j) hL hhigh'

private lemma blockMap_left_eq_cutLeft {W : Type*} {c' : ℕ → W} {M a μ₀ e μ : ℕ}
    {f : W → V} (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f)) (hμ' : IsDepth c' (ℓ ∘ f) μ₀)
    (he : (ℓ ∘ f) (c' 0) - μ₀ = ℓ (c 0) - μ + e)
    {j : ℕ} (hej : e ≤ j) (hjμ₀ : j ≤ e + μ₀) (hjμ : j ≤ μ)
    (hhigh : ∀ p < a, ℓ (c 0) - μ + j < ℓ (c p)) :
    blockMap c N ℓ M a f (cutLeft c' M (ℓ ∘ f) (μ₀ - (j - e))) =
      cutLeft c N ℓ (μ - j) := by
  have hroot : ℓ (c (a + M)) = ℓ (f (c' 0)) := by
    rw [hf.apply_add M le_rfl, h'.last]
  have hhe : ℓ (f (c' 0)) - (μ₀ : ℤ) = ℓ (c 0) - μ + e := by
    simpa [Function.comp_apply] using he
  have hsub1 : ((μ₀ - (j - e) : ℕ) : ℤ) = (μ₀ : ℤ) - ((j - e : ℕ) : ℤ) :=
    Nat.cast_sub (by omega : j - e ≤ μ₀)
  have hsub2 : ((j - e : ℕ) : ℤ) = (j : ℤ) - e := Nat.cast_sub hej
  have hsub3 : ((μ - j : ℕ) : ℤ) = (μ : ℤ) - j := Nat.cast_sub hjμ
  have hblock : ∃ q ≤ M, (ℓ ∘ f) (c' q) = ℓ (c 0) - μ + j := by
    obtain ⟨q, hqM, hq⟩ := exists_label_of_depth h' hμ' (t := j - e) (by omega)
    refine ⟨q, hqM, ?_⟩
    have hq' : ℓ (f (c' q)) = ℓ (f (c' 0)) - μ₀ + ((j - e : ℕ) : ℤ) := hq
    rw [hsub2] at hq'
    change ℓ (f (c' q)) = ℓ (c 0) - μ + j
    omega
  have hr : ℓ (c 0) - ((μ - j : ℕ) : ℤ) = ℓ (c 0) - μ + j := by
    rw [hsub3]
    omega
  have hr' : (ℓ ∘ f) (c' 0) - ((μ₀ - (j - e) : ℕ) : ℤ) = ℓ (c 0) - μ + j := by
    change ℓ (f (c' 0)) - ((μ₀ - (j - e) : ℕ) : ℤ) = ℓ (c 0) - μ + j
    rw [hsub1, hsub2]
    omega
  exact blockMap_cutLeft_eq h hf h' hhigh hblock (μ - j) (μ₀ - (j - e)) hr hr'

private lemma block_inner_pos {W : Type*} {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (hf : IsContourBlock c N c' M a f) {w : W} (hw : w ≠ c' 0) {p : ℕ}
    (hp : cutVertex c N p = .inl (f w)) : a < p ∧ p < a + M := by
  have hpN : p ≤ N := by
    by_contra hnot
    have hp' := hp
    rw [cutVertex, ite_eq_right (by omega : ¬ p ≤ N)] at hp'
    cases hp'
  have hcp : c p = f w := by
    rw [cutVertex_of_le c N hpN] at hp
    exact Sum.inl.inj hp
  exact hf.lt_of_apply_eq w p hw hpN hcp

private lemma IsContourBlock.entry_aux {W : Type*} {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f)) {x y : V ⊕ ℕ}
    (hx : ∀ p, cutVertex c N p = x → a + M < p)
    {w : W} (hw : w ≠ c' 0) (hy : y = .inl (f w))
    (hadj : (cutGraph c N ℓ).Adj x y) :
    ∃ r : ℕ, 1 ≤ r ∧
      x = blockMap c N ℓ M a f (cutRight c' M r) ∧
      (cutGraph c' M (ℓ ∘ f)).Adj (cutRight c' M r) (.inl w) := by
  have hadj_orig := hadj
  obtain ⟨i, j, harc, hend⟩ := hadj
  have hiy : cutVertex c N i = .inl (f w) := by
    rcases hend with ⟨hix, hjy⟩ | ⟨hiy, hjx⟩
    · have hi_after := hx i hix
      have hj_inner := block_inner_pos hf hw (hjy.trans hy)
      have := harc.1
      omega
    · exact hiy.trans hy
  have hjx : cutVertex c N j = x := by
    rcases hend with ⟨hix, hjy⟩ | ⟨hiy, hjx⟩
    · have hi_after := hx i hix
      have hj_inner := block_inner_pos hf hw (hjy.trans hy)
      have := harc.1
      omega
    · exact hjx
  have hi_pos := block_inner_pos hf hw hiy
  have hiN : i ≤ N := hi_pos.2.le.trans hf.add_le
  have hcj : c i = f w := by
    rw [cutVertex_of_le c N hiN] at hiy
    exact Sum.inl.inj hiy
  let i0 := i - a
  have hi0M : i0 ≤ M := by dsimp [i0]; omega
  have hi0_pos : 0 < i0 := by dsimp [i0]; omega
  have hci' : c' i0 = w := by
    apply hf.injective
    rw [← hf.apply_add i0 hi0M]
    have hi_eq : a + i0 = i := by dsimp [i0]; omega
    rw [hi_eq, hcj]
  have hi0_inl : cutVertex c' M i0 = .inl w := by
    rw [cutVertex_of_le c' M hi0M, hci']
  have hj_after := hx j hjx
  have hj_label : cutLabelAt c N ℓ j = ℓ (f w) - 1 := by
    have h1 := harc.2.1
    have hi_lab : cutLabelAt c N ℓ i = ℓ (f w) := by
      rw [cutLabelAt, hiy, cutLabel_inl]
    omega
  have hi_lab : cutLabelAt c N ℓ i = ℓ (f w) := by
    rw [cutLabelAt, hiy, cutLabel_inl]
  have hxnot : ∀ w', x ≠ .inl (f w') := by
    intro w' hxw
    by_cases hw' : w' = c' 0
    · subst w'
      have haMroot : cutVertex c N (a + M) = .inl (f (c' 0)) := by
        rw [cutVertex_of_le c N hf.add_le, hf.apply_add M le_rfl, h'.last]
      have hcontra := hx (a + M) (haMroot.trans hxw.symm)
      omega
    · obtain ⟨p, hpN, hcp⟩ := h.exists_eq (f w')
      have hpvert : cutVertex c N p = .inl (f w') := by
        rw [cutVertex_of_le c N hpN, hcp]
      have hout := hx p (hpvert.trans hxw.symm)
      have hpin := hf.lt_of_apply_eq w' p hw' hpN hcp
      omega
  have hadj' : (cutGraph c N ℓ).Adj x (.inl (f w)) := by
    rw [← hy]
    exact hadj_orig
  have hle : ℓ (f w) ≤ ℓ (f (c' 0)) :=
    IsContourBlock.le_of_adj hf h' hxnot hw hadj'
  let Δ : ℤ := ℓ (f (c' 0)) - ℓ (f w)
  have hΔnon : 0 ≤ Δ := by dsimp [Δ]; omega
  let s : ℕ := Δ.toNat
  have hs_cast : (s : ℤ) = Δ := Int.toNat_of_nonneg hΔnon
  let r : ℕ := s + 1
  have hroot : ℓ (c (a + M)) = ℓ (f (c' 0)) := by
    rw [hf.apply_add M le_rfl, h'.last]
  have hr_root : (r : ℤ) = ℓ (f (c' 0)) - ℓ (f w) + 1 := by
    dsimp [r, s]
    rw [Int.toNat_of_nonneg hΔnon]
  have hcutRight_label : cutLabelAt c' M (ℓ ∘ f) (M + r) = ℓ (f w) - 1 := by
    rw [h'.cutLabelAt_add r]
    change ℓ (f (c' 0)) - (r : ℤ) = ℓ (f w) - 1
    omega
  have harc' : IsCutArc c' M (ℓ ∘ f) i0 (M + r) := by
    refine ⟨by dsimp [i0, r]; omega, ?_, ?_⟩
    · rw [hcutRight_label]
      rw [cutLabelAt_of_le c' M (ℓ ∘ f) hi0M, hci']
      rfl
    · intro k hik hkj
      rw [cutLabelAt_of_le c' M (ℓ ∘ f) hi0M, hci']
      by_cases hkM : k ≤ M
      · have haj : a + k < j := by
          have := hf.add_le
          have : a + k ≤ a + M := by omega
          omega
        have hai : i ≤ a + k := by dsimp [i0] at hik; omega
        have hwhole := harc.2.2 (a + k) hai haj
        have hlab_eq : cutLabelAt c N ℓ (a + k) = (ℓ ∘ f) (c' k) := by
          rw [cutLabelAt_of_le c N ℓ (by have := hf.add_le; omega)]
          change ℓ (c (a + k)) = ℓ (f (c' k))
          rw [hf.apply_add k hkM]
        rw [hlab_eq, hi_lab] at hwhole
        rw [cutLabelAt_of_le c' M (ℓ ∘ f) hkM]
        exact hwhole
      · have hkgt : M < k := lt_of_not_ge hkM
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hkgt.le
        have hu_pos : 1 ≤ u := by
          by_contra hnot
          have : u = 0 := by omega
          subst u
          omega
        have hkr : u < r := by dsimp [r] at hkj ⊢; omega
        have hk_eq : k = M + u := hu
        have hlab_block : cutLabelAt c' M (ℓ ∘ f) k = ℓ (f (c' 0)) - u := by
          rw [hk_eq, h'.cutLabelAt_add u]
          change ℓ (f (c' 0)) - (u : ℤ) = _
          rfl
        rw [hlab_block]
        change ℓ (f w) ≤ ℓ (f (c' 0)) - (u : ℤ)
        have hu_le : (u : ℤ) ≤ Δ := by
          have hur : (u : ℤ) ≤ r := by exact_mod_cast hkr.le
          dsimp [r, s] at hur
          rw [Int.toNat_of_nonneg hΔnon] at hur
          omega
        dsimp [Δ] at hu_le
        omega
  have hinner_adj : (cutGraph c' M (ℓ ∘ f)).Adj (.inl w) (cutRight c' M r) := by
    refine ⟨i0, M + r, harc', Or.inl ⟨hi0_inl, ?_⟩⟩
    rfl
  have hx_block : x = blockMap c N ℓ M a f (cutRight c' M r) := by
    have hcr : cutRight c' M r = (.inr s : W ⊕ ℕ) := by
      dsimp [r]
      rw [Nat.add_one, cutRight_add_one]
    rw [hcr, hjx.symm]
    change cutVertex c N j = cutVertex c N (sInf {p | a + M ≤ p ∧
      cutLabelAt c N ℓ p = ℓ (c (a + M)) - (s : ℤ) - 1})
    congr 1
    have hmem : j ∈ {p | a + M ≤ p ∧
        cutLabelAt c N ℓ p = ℓ (c (a + M)) - (s : ℤ) - 1} := by
      refine ⟨by omega, ?_⟩
      rw [hj_label, hroot, hs_cast]
      dsimp [Δ]
      omega
    have hsInf : sInf {p | a + M ≤ p ∧
        cutLabelAt c N ℓ p = ℓ (c (a + M)) - (s : ℤ) - 1} = j := by
      apply le_antisymm
      · exact Nat.sInf_le hmem
      · refine le_csInf ⟨j, hmem⟩ ?_
        intro p hp
        by_contra hlt
        have hplt : p < j := lt_of_not_ge hlt
        have hip : i ≤ p := by have := hp.1; have := hi_pos.2; omega
        have hwhole := harc.2.2 p hip hplt
        have hplab := hp.2
        rw [hroot, hs_cast] at hplab
        have hi_lab' : cutLabelAt c N ℓ i = ℓ (f w) := hi_lab
        rw [hi_lab'] at hwhole
        dsimp [Δ] at hplab
        omega
    rw [hsInf]
  refine ⟨r, ?_, hx_block, ?_⟩
  · dsimp [r]; omega
  · exact hinner_adj.symm

private lemma block_cutLabelAt_eq {W : Type*} {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (hf : IsContourBlock c N c' M a f) {p : ℕ} (hp : p ≤ M) :
    cutLabelAt c' M (ℓ ∘ f) p = cutLabelAt c N ℓ (a + p) := by
  rw [cutLabelAt_of_le c' M (ℓ ∘ f) hp,
    cutLabelAt_of_le c N ℓ (by have := hf.add_le; omega)]
  rw [hf.apply_add p hp]
  rfl

private lemma block_inner_eq_cutVertex {W : Type*} {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (hf : IsContourBlock c N c' M a f) {w : W} (hw : w ≠ c' 0) {p : ℕ}
    (hp : cutVertex c N p = .inl (f w)) : cutVertex c' M (p - a) = .inl w := by
  have hpin := block_inner_pos hf hw hp
  have hpM : p - a ≤ M := by omega
  have hpN : p ≤ N := by have := hf.add_le; omega
  have hcp : c p = f w := by
    rw [cutVertex_of_le c N hpN] at hp
    exact Sum.inl.inj hp
  have hc' : c' (p - a) = w := by
    apply hf.injective
    rw [← hf.apply_add (p - a) hpM]
    have hpeq : a + (p - a) = p := by omega
    rw [hpeq, hcp]
  rw [cutVertex_of_le c' M hpM, hc']

private lemma IsContourBlock.adj_inner_inner {W : Type*} {c' : ℕ → W} {M a : ℕ}
    {f : W → V} (hf : IsContourBlock c N c' M a f) {v w : W}
    (hv : v ≠ c' 0) (hw : w ≠ c' 0)
    (hadj : (cutGraph c N ℓ).Adj (.inl (f v)) (.inl (f w))) :
    (cutGraph c' M (ℓ ∘ f)).Adj (.inl v) (.inl w) := by
  obtain ⟨i, j, harc, hend⟩ := hadj
  have mk_adj : ∀ (v' w' : W), v' ≠ c' 0 → w' ≠ c' 0 →
      ∀ (p q : ℕ), cutVertex c N p = .inl (f v') →
      cutVertex c N q = .inl (f w') → IsCutArc c N ℓ p q →
      (cutGraph c' M (ℓ ∘ f)).Adj (.inl v') (.inl w') := by
    intro v' w' hv' hw' p q hpv hpw pq_arc
    have hpin := block_inner_pos hf hv' hpv
    have hqin := block_inner_pos hf hw' hpw
    have hpM : p - a ≤ M := by omega
    have hqM : q - a ≤ M := by omega
    have harc' : IsCutArc c' M (ℓ ∘ f) (p - a) (q - a) := by
      have hpq := pq_arc.1
      refine ⟨by omega, ?_, ?_⟩
      · rw [block_cutLabelAt_eq hf hpM, block_cutLabelAt_eq hf hqM]
        have hpa : a + (p - a) = p := by omega
        have hqa : a + (q - a) = q := by omega
        rw [hpa, hqa]
        exact pq_arc.2.1
      · intro k hpk hkq
        have hkM : k ≤ M := by omega
        have hpa : a + (p - a) = p := by omega
        rw [block_cutLabelAt_eq hf hpM, hpa, block_cutLabelAt_eq hf hkM]
        exact pq_arc.2.2 (a + k) (by omega) (by omega)
    refine ⟨p - a, q - a, harc', Or.inl ⟨?_, ?_⟩⟩
    · exact block_inner_eq_cutVertex hf hv' hpv
    · exact block_inner_eq_cutVertex hf hw' hpw
  rcases hend with ⟨hix, hjy⟩ | ⟨hiy, hjx⟩
  · exact mk_adj v w hv hw i j hix hjy harc
  · exact (mk_adj w v hw hv i j hiy hjx harc).symm

private lemma cutVertex_inr_iff_local {p s : ℕ} :
    cutVertex c N p = (.inr s : V ⊕ ℕ) ↔ p = N + s + 1 := by
  by_cases hp : p ≤ N
  · have hne : p ≠ N + s + 1 := by omega
    simp [cutVertex, hp, hne]
  · simp only [cutVertex, hp, ite_false, Sum.inr.injEq]
    constructor <;> intro h <;> omega

private lemma IsContourBlock.adj_inr_succ {W : Type*} {c' : ℕ → W} {M : ℕ}
    {f : W → V} (h' : IsLabelledContour c' M (ℓ ∘ f)) (r : ℕ) :
    (cutGraph c' M (ℓ ∘ f)).Adj (.inr r) (.inr (r + 1)) := by
  refine ⟨M + r + 1, M + r + 2, ?_, Or.inl ⟨?_, ?_⟩⟩
  · refine ⟨by omega, ?_, ?_⟩
    · have h1 := h'.cutLabelAt_add (r + 1)
      have h2 := h'.cutLabelAt_add (r + 2)
      rw [show M + r + 2 = M + (r + 2) by omega,
        show M + r + 1 = M + (r + 1) by omega, h1, h2]
      push_cast
      change ℓ (f (c' 0)) - ((r : ℤ) + 2) = ℓ (f (c' 0)) - ((r : ℤ) + 1) - 1
      omega
    · intro k hk1 hk2
      have hk : k = M + r + 1 := by omega
      rw [hk]
  · exact cutVertex_add_add_one c' M r
  · rw [show M + r + 2 = M + (r + 1) + 1 by omega, cutVertex_add_add_one c' M (r + 1)]

private lemma exists_walk_of_sequence {U : Type*} {G : SimpleGraph U} (b : ℕ → U)
    (n : ℕ) (hb : ∀ k < n, G.Adj (b k) (b (k + 1))) :
    ∃ p : G.Walk (b 0) (b n), p.length = n := by
  induction n generalizing b with
  | zero => exact ⟨.nil, rfl⟩
  | succ n ih =>
      obtain ⟨p, hp⟩ := ih (fun k => b (k + 1)) (fun k hk => by
        simpa only [Nat.add_assoc, Nat.reduceAdd] using hb (k + 1) (by omega))
      refine ⟨p.cons (hb 0 (by omega)), ?_⟩
      simp [hp]

private noncomputable def innerPre {W : Type*} (c' : ℕ → W) (f : W → V)
    (x : V ⊕ ℕ) : W := by
  classical
  exact if h : ∃ w, w ≠ c' 0 ∧ x = .inl (f w) then Classical.choose h else c' 0

private lemma innerPre_ne {W : Type*} {c' : ℕ → W} {f : W → V} {x : V ⊕ ℕ}
    (hx : ∃ w, w ≠ c' 0 ∧ x = .inl (f w)) : innerPre c' f x ≠ c' 0 := by
  classical
  rw [innerPre, dite_eq_left hx]
  exact (Classical.choose_spec hx).1

private lemma innerPre_spec {W : Type*} {c' : ℕ → W} {f : W → V} {x : V ⊕ ℕ}
    (hx : ∃ w, w ≠ c' 0 ∧ x = .inl (f w)) : x = .inl (f (innerPre c' f x)) := by
  classical
  rw [innerPre, dite_eq_left hx]
  exact (Classical.choose_spec hx).2

private noncomputable def goodPre {W : Type*} (c' : ℕ → W) (f : W → V)
    (μ μ₀ e : ℕ) (x : V ⊕ ℕ) : W ⊕ ℕ :=
  match x with
  | .inl _ => .inl (innerPre c' f x)
  | .inr s => .inr (e + μ₀ + s - μ)

private def IsGoodVertex {W : Type*} (c' : ℕ → W) (f : W → V) (B μ : ℕ)
    (x : V ⊕ ℕ) : Prop :=
  (∃ w, w ≠ c' 0 ∧ x = .inl (f w)) ∨
    (∃ s, x = .inr s ∧ -1 ≤ (μ : ℤ) - s - 1 ∧ (μ : ℤ) - s - 1 ≤ 2 * B + 1)

private lemma goodPre_blockMap {W : Type*} {c' : ℕ → W} {M a μ₀ e μ B : ℕ} {f : W → V}
    (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f))
    (he : (ℓ ∘ f) (c' 0) - μ₀ = ℓ (c 0) - μ + e)
    (hroot : (2 * B + 2 : ℤ) ≤ (e : ℤ) + μ₀)
    (hhigh : ∀ p, a + M ≤ p → p ≤ N → ℓ (c 0) - μ + (2 * B + 2) ≤ ℓ (c p))
    {x : V ⊕ ℕ} (hx : IsGoodVertex c' f B μ x) :
    blockMap c N ℓ M a f (goodPre c' f μ μ₀ e x) = x := by
  rcases hx with ⟨w, hw, rfl⟩ | ⟨s, rfl, hslo, hshi⟩
  · have hspec := innerPre_spec (c' := c') (f := f) ⟨w, hw, rfl⟩
    change (.inl (f (innerPre c' f (.inl (f w)))) : V ⊕ ℕ) = .inl (f w)
    exact hspec.symm
  · unfold goodPre
    have hμle : μ ≤ e + μ₀ + s := by
      have h1 : (μ : ℤ) - s - 1 ≤ 2 * B + 1 := hshi
      have h2 : (2 * B + 2 : ℤ) ≤ (e : ℤ) + μ₀ := hroot
      omega
    have hhigh_s : ∀ p, a + M ≤ p → p ≤ N → ℓ (c 0) - (s + 1) < ℓ (c p) := by
      intro p hp1 hp2
      have htarget : ℓ (c 0) - (s + 1) = ℓ (c 0) - μ + ((μ : ℤ) - s - 1) := by
        omega
      rw [htarget]
      have hh := hhigh p hp1 hp2
      have : ℓ (c 0) - μ + ((μ : ℤ) - s - 1) ≤ ℓ (c 0) - μ + (2 * B + 1) := by omega
      omega
    have h := blockMap_new h hf h' he (r := e + μ₀ + s - μ) rfl hμle hhigh_s
    exact h

private lemma new_new_adj_delta (h : IsLabelledContour c N ℓ) {s t : ℕ}
    (hadj : (cutGraph c N ℓ).Adj (.inr s) (.inr t)) : s + 1 = t ∨ t + 1 = s := by
  obtain ⟨i, j, harc, hend⟩ := hadj
  have hlab (r : ℕ) : cutLabelAt c N ℓ (N + r + 1) = ℓ (c 0) - ((r : ℤ) + 1) := by
    have := h.cutLabelAt_add (r + 1)
    simpa [Nat.add_assoc, Nat.cast_add, Nat.cast_one] using this
  rcases hend with ⟨hix, hjy⟩ | ⟨hiy, hjx⟩
  · have hi : i = N + s + 1 := cutVertex_inr_iff_local.1 hix
    have hj : j = N + t + 1 := cutVertex_inr_iff_local.1 hjy
    have hlabrel := harc.2.1
    rw [hi, hj, hlab s, hlab t] at hlabrel
    left
    have hcast : (t : ℤ) = (s : ℤ) + 1 := by omega
    exact_mod_cast hcast.symm
  · have hi : i = N + t + 1 := cutVertex_inr_iff_local.1 hiy
    have hj : j = N + s + 1 := cutVertex_inr_iff_local.1 hjx
    have hlabrel := harc.2.1
    rw [hi, hj, hlab t, hlab s] at hlabrel
    right
    have hcast : (s : ℤ) = (t : ℤ) + 1 := by omega
    exact_mod_cast hcast.symm

private lemma preNew_succ {μ μ₀ e s : ℕ} (hμle : μ ≤ e + μ₀ + s) :
    e + μ₀ + (s + 1) - μ = (e + μ₀ + s - μ) + 1 := by
  have h1 : (e + μ₀ + (s + 1) - μ : ℕ) = e + μ₀ + s - μ + 1 := by
    have hcast : ((e + μ₀ + (s + 1) - μ : ℕ) : ℤ) =
        ((e + μ₀ + s - μ : ℕ) : ℤ) + 1 := by
      rw [Nat.cast_sub (by omega : μ ≤ e + μ₀ + (s + 1)), Nat.cast_sub hμle]
      omega
    exact_mod_cast hcast
  exact h1

private lemma goodPre_adj_inner_new {W : Type*} {c' : ℕ → W} {M a μ₀ e μ B : ℕ}
    {f : W → V} (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f))
    (he : (ℓ ∘ f) (c' 0) - μ₀ = ℓ (c 0) - μ + e)
    (hroot : (2 * B + 2 : ℤ) ≤ (e : ℤ) + μ₀)
    {w : W} (hw : w ≠ c' 0) {t : ℕ}
    (_htlo : -1 ≤ (μ : ℤ) - t - 1) (hthi : (μ : ℤ) - t - 1 ≤ 2 * B + 1)
    (hadj : (cutGraph c N ℓ).Adj (.inl (f w)) (.inr t)) :
    (cutGraph c' M (ℓ ∘ f)).Adj (goodPre c' f μ μ₀ e (.inl (f w)))
      (goodPre c' f μ μ₀ e (.inr t)) := by
  have hafter : ∀ p, cutVertex c N p = (.inr t : V ⊕ ℕ) → a + M < p := by
    intro p hp
    rw [cutVertex_inr_iff_local] at hp
    have := hf.add_le
    omega
  have hspec : (.inl (f w) : V ⊕ ℕ) = .inl (f (innerPre c' f (.inl (f w)))) :=
    innerPre_spec ⟨w, hw, rfl⟩
  obtain ⟨r, _, hyblock, hadj'⟩ := IsContourBlock.entry_aux h hf h'
    (x := (.inr t : V ⊕ ℕ)) (y := .inl (f w)) hafter
    (innerPre_ne ⟨w, hw, rfl⟩) hspec hadj.symm
  have hroot' : (ℓ ∘ f) (c' 0) = ℓ (c 0) - μ + e + μ₀ := by
    have hhe : (ℓ ∘ f) (c' 0) - (μ₀ : ℤ) = ℓ (c 0) - μ + e := he
    omega
  have hμle_t : μ ≤ e + μ₀ + t := by
    have h2 : (2 * B + 2 : ℤ) ≤ (e : ℤ) + μ₀ := hroot
    omega
  have hr_eq : r = (e + μ₀ + t - μ) + 1 := by
    have hlab1 := congrArg (cutLabel c ℓ) hyblock
    have hlabel := IsContourBlock.cutLabel_blockMap h hf h' (cutRight c' M r)
    have hcrlab : cutLabel c' (ℓ ∘ f) (cutRight c' M r) = (ℓ ∘ f) (c' 0) - r := by
      simpa [cutRight, cutLabelAt] using h'.cutLabelAt_add r
    have hnewlab : cutLabel c ℓ (.inr t : V ⊕ ℕ) = ℓ (c 0) - (t + 1) := by
      rw [cutLabel_inr]
      omega
    have hrel : (ℓ ∘ f) (c' 0) - (r : ℤ) = ℓ (c 0) - (t + 1) := by
      have htmp := hlabel.symm.trans hlab1.symm
      rw [hcrlab, hnewlab] at htmp
      exact htmp
    have hcastr : (r : ℤ) = ((e + μ₀ + t - μ : ℕ) : ℤ) + 1 := by
      rw [Nat.cast_sub hμle_t]
      omega
    exact_mod_cast hcastr
  have hcutr : cutRight c' M r = (.inr (e + μ₀ + t - μ) : W ⊕ ℕ) := by
    rw [hr_eq]
    exact cutRight_add_one c' M (e + μ₀ + t - μ)
  change (cutGraph c' M (ℓ ∘ f)).Adj (.inl (innerPre c' f (.inl (f w))))
    (.inr (e + μ₀ + t - μ))
  rw [← hcutr]
  exact hadj'.symm

private lemma goodPre_adj {W : Type*} {c' : ℕ → W} {M a μ₀ e μ B : ℕ} {f : W → V}
    (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f))
    (he : (ℓ ∘ f) (c' 0) - μ₀ = ℓ (c 0) - μ + e)
    (hroot : (2 * B + 2 : ℤ) ≤ (e : ℤ) + μ₀)
    {x y : V ⊕ ℕ} (hx : IsGoodVertex c' f B μ x) (hy : IsGoodVertex c' f B μ y)
    (hadj : (cutGraph c N ℓ).Adj x y) :
    (cutGraph c' M (ℓ ∘ f)).Adj (goodPre c' f μ μ₀ e x) (goodPre c' f μ μ₀ e y) := by
  rcases hx with hxin | ⟨s, rfl, hslo, hshi⟩
  · rcases hy with hyin | ⟨t, rfl, htlo, hthi⟩
    · obtain ⟨w, hw, rfl⟩ := hxin
      obtain ⟨v, hv, rfl⟩ := hyin
      have hprex : (.inl (f w) : V ⊕ ℕ) = .inl (f (innerPre c' f (.inl (f w)))) :=
        innerPre_spec ⟨w, hw, rfl⟩
      have hprey : (.inl (f v) : V ⊕ ℕ) = .inl (f (innerPre c' f (.inl (f v)))) :=
        innerPre_spec ⟨v, hv, rfl⟩
      rw [hprex, hprey] at hadj
      change (cutGraph c' M (ℓ ∘ f)).Adj
        (.inl (innerPre c' f (.inl (f w)))) (.inl (innerPre c' f (.inl (f v))))
      exact IsContourBlock.adj_inner_inner hf (innerPre_ne ⟨w, hw, rfl⟩)
        (innerPre_ne ⟨v, hv, rfl⟩) hadj
    · obtain ⟨w, hw, rfl⟩ := hxin
      exact goodPre_adj_inner_new h hf h' he hroot hw htlo hthi hadj
  · rcases hy with hyin | ⟨t, rfl, htlo, hthi⟩
    · obtain ⟨v, hv, rfl⟩ := hyin
      exact (goodPre_adj_inner_new h hf h' he hroot hv hslo hshi hadj.symm).symm
    · change (cutGraph c' M (ℓ ∘ f)).Adj (.inr (e + μ₀ + s - μ))
        (.inr (e + μ₀ + t - μ))
      have hμle_s : μ ≤ e + μ₀ + s := by
        have h2 : (2 * B + 2 : ℤ) ≤ (e : ℤ) + μ₀ := hroot
        omega
      have hμle_t : μ ≤ e + μ₀ + t := by
        have h2 : (2 * B + 2 : ℤ) ≤ (e : ℤ) + μ₀ := hroot
        omega
      rcases new_new_adj_delta h hadj with hst | hts
      · have hpre : e + μ₀ + t - μ = (e + μ₀ + s - μ) + 1 := by
          have hst' : t = s + 1 := hst.symm
          rw [hst']
          exact preNew_succ hμle_s
        rw [hpre]
        exact IsContourBlock.adj_inr_succ h' (e + μ₀ + s - μ)
      · have hpre : e + μ₀ + s - μ = (e + μ₀ + t - μ) + 1 := by
          have hts' : s = t + 1 := hts.symm
          rw [hts']
          exact preNew_succ hμle_t
        rw [hpre]
        exact (IsContourBlock.adj_inr_succ h' (e + μ₀ + t - μ)).symm

private lemma cutLeft_block_eq_inl {W : Type*} {c' : ℕ → W} {M μ' : ℕ} {ℓ' : W → ℤ}
    (h' : IsLabelledContour c' M ℓ') (hμ' : IsDepth c' ℓ' μ') {t : ℕ} (ht : t ≤ μ') :
    ∃ q ≤ M, cutLeft c' M ℓ' (μ' - t) = .inl (c' q) := by
  obtain ⟨q, hqM, hq⟩ := exists_label_of_depth h' hμ' ht
  have hqmem : cutLabelAt c' M ℓ' q = ℓ' (c' 0) - ((μ' - t : ℕ) : ℤ) := by
    rw [cutLabelAt_of_le c' M ℓ' hqM]
    have hcast : ((μ' - t : ℕ) : ℤ) = (μ' : ℤ) - t := Nat.cast_sub ht
    rw [hcast]
    omega
  have hne : {p : ℕ | cutLabelAt c' M ℓ' p = ℓ' (c' 0) - ((μ' - t : ℕ) : ℤ)}.Nonempty :=
    ⟨q, hqmem⟩
  have hsInf_le : sInf {p : ℕ | cutLabelAt c' M ℓ' p =
      ℓ' (c' 0) - ((μ' - t : ℕ) : ℤ)} ≤ q := Nat.sInf_le hqmem
  have hsInfM : sInf {p : ℕ | cutLabelAt c' M ℓ' p =
      ℓ' (c' 0) - ((μ' - t : ℕ) : ℤ)} ≤ M := hsInf_le.trans hqM
  refine ⟨sInf {p : ℕ | cutLabelAt c' M ℓ' p =
      ℓ' (c' 0) - ((μ' - t : ℕ) : ℤ)}, hsInfM, ?_⟩
  unfold cutLeft
  rw [cutVertex_of_le c' M hsInfM]

private lemma innerPre_eq_of {W : Type*} {c' : ℕ → W} {f : W → V}
    (hinj : Function.Injective f) {x : V ⊕ ℕ} {w : W} (hw : w ≠ c' 0)
    (hx : x = .inl (f w)) : innerPre c' f x = w := by
  have hspec := innerPre_spec (c' := c') (f := f) ⟨w, hw, hx⟩
  rw [hx] at hspec ⊢
  exact (hinj (Sum.inl.inj hspec)).symm

private lemma mapped_inner_segment {W : Type*} {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (_h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (_h' : IsLabelledContour c' M (ℓ ∘ f))
    {x0 x1 : V ⊕ ℕ} (ω : (cutGraph c N ℓ).Walk x0 x1) {s e : ℕ}
    (hse : s ≤ e) (he : e ≤ ω.length)
    (hinner : ∀ t, s ≤ t → t ≤ e →
      ∃ w, w ≠ c' 0 ∧ ω.getVert t = .inl (f w)) :
    ∃ P : (cutGraph c' M (ℓ ∘ f)).Walk
        (.inl (innerPre c' f (ω.getVert s))) (.inl (innerPre c' f (ω.getVert e))),
      P.length = e - s := by
  classical
  let b : ℕ → W ⊕ ℕ := fun k => .inl (innerPre c' f (ω.getVert (s + k)))
  have hb : ∀ k < e - s, (cutGraph c' M (ℓ ∘ f)).Adj (b k) (b (k + 1)) := by
    intro k hk
    have ht1 : s + k ≤ e := by omega
    have ht2 : s + (k + 1) ≤ e := by omega
    have hadj := ω.adj_getVert_succ (i := s + k) (by omega)
    have hine1 := hinner (s + k) (by omega) ht1
    have hine2 := hinner (s + k + 1) (by omega) ht2
    have hspec1 : ω.getVert (s + k) = .inl (f (innerPre c' f (ω.getVert (s + k)))) :=
      innerPre_spec hine1
    have hspec2 : ω.getVert (s + k + 1) =
        .inl (f (innerPre c' f (ω.getVert (s + k + 1)))) := innerPre_spec hine2
    have hadj' : (cutGraph c N ℓ).Adj
        (.inl (f (innerPre c' f (ω.getVert (s + k)))))
        (.inl (f (innerPre c' f (ω.getVert (s + k + 1))))) := by
      rw [← hspec1, ← hspec2, add_assoc]
      exact hadj
    have := IsContourBlock.adj_inner_inner hf (innerPre_ne hine1) (innerPre_ne hine2) hadj'
    simpa [b, Nat.add_assoc] using this
  obtain ⟨P, hP⟩ := exists_walk_of_sequence b (e - s) hb
  have hb0 : b 0 = .inl (innerPre c' f (ω.getVert s)) := by
    dsimp [b]
  have hbn : b (e - s) = .inl (innerPre c' f (ω.getVert e)) := by
    dsimp [b]
    rw [Nat.add_sub_of_le hse]
  refine ⟨P.copy hb0 hbn, ?_⟩
  rw [SimpleGraph.Walk.length_copy, hP]

private lemma mapped_good_segment {W : Type*} {c' : ℕ → W} {M a μ₀ e μ B : ℕ} {f : W → V}
    (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f))
    (he : (ℓ ∘ f) (c' 0) - μ₀ = ℓ (c 0) - μ + e)
    (hroot : (2 * B + 2 : ℤ) ≤ (e : ℤ) + μ₀)
    (_hhigh : ∀ p, a + M ≤ p → p ≤ N → ℓ (c 0) - μ + (2 * B + 2) ≤ ℓ (c p))
    {x0 x1 : V ⊕ ℕ} (ω : (cutGraph c N ℓ).Walk x0 x1) {s e' : ℕ}
    (hse : s ≤ e') (he' : e' ≤ ω.length)
    (hgood : ∀ t, s ≤ t → t ≤ e' → IsGoodVertex c' f B μ (ω.getVert t)) :
    ∃ P : (cutGraph c' M (ℓ ∘ f)).Walk
        (goodPre c' f μ μ₀ e (ω.getVert s)) (goodPre c' f μ μ₀ e (ω.getVert e')),
      P.length = e' - s := by
  classical
  let b : ℕ → W ⊕ ℕ := fun k => goodPre c' f μ μ₀ e (ω.getVert (s + k))
  have hb : ∀ k < e' - s, (cutGraph c' M (ℓ ∘ f)).Adj (b k) (b (k + 1)) := by
    intro k hk
    have ht1 : s + k ≤ e' := by omega
    have ht2 : s + k + 1 ≤ e' := by omega
    have hadj := ω.adj_getVert_succ (i := s + k) (by omega)
    have h1 := hgood (s + k) (by omega) ht1
    have h2 := hgood (s + k + 1) (by omega) ht2
    have hadj' : (cutGraph c N ℓ).Adj (ω.getVert (s + k)) (ω.getVert (s + k + 1)) := by
      simpa [Nat.add_assoc] using hadj
    exact goodPre_adj h hf h' he hroot h1 h2 hadj'
  obtain ⟨P, hP⟩ := exists_walk_of_sequence b (e' - s) hb
  have hb0 : b 0 = goodPre c' f μ μ₀ e (ω.getVert s) := by
    dsimp [b]
  have hbn : b (e' - s) = goodPre c' f μ μ₀ e (ω.getVert e') := by
    dsimp [b]
    rw [Nat.add_sub_of_le hse]
  refine ⟨P.copy hb0 hbn, ?_⟩
  rw [SimpleGraph.Walk.length_copy, hP]

private lemma cutVertex_inl_le {p : ℕ} {v : V} (hp : cutVertex c N p = .inl v) : p ≤ N := by
  by_contra hnot
  rw [cutVertex, ite_eq_right (by omega : ¬ p ≤ N)] at hp
  cases hp

private lemma cutVertex_inl_eq {p : ℕ} {v : V} (hp : cutVertex c N p = .inl v) : c p = v := by
  have hpN := cutVertex_inl_le hp
  rw [cutVertex_of_le c N hpN] at hp
  exact Sum.inl.inj hp

private lemma exists_getVert_of_mem_support {U : Type*} {G : SimpleGraph U} {x0 x1 x : U}
    {p : G.Walk x0 x1} (hx : x ∈ p.support) : ∃ t ≤ p.length, p.getVert t = x := by
  rw [List.mem_iff_get] at hx
  obtain ⟨⟨t, ht⟩, hget⟩ := hx
  have htlen : t ≤ p.length := by
    have := p.length_support
    omega
  refine ⟨t, htlen, ?_⟩
  rw [p.getVert_eq_support_getElem htlen]
  exact hget

private lemma common_vertex_not_mem_support
    {W₀ : Type*} {c₀ : ℕ → W₀} {M₀ a₀ : ℕ} {f₀ : W₀ → V}
    {ι : Type*} {W : ι → Type*} {c' : ∀ i, ℕ → W i} {M a : ι → ℕ} {f : ∀ i, W i → V}
    {μ B : ℕ} (h₀ : IsLabelledContour c₀ M₀ (ℓ ∘ f₀))
    (hf₀ : IsContourBlock c N c₀ M₀ a₀ f₀)
    (hf : ∀ i, IsContourBlock c N (c' i) (M i) (a i) (f i))
    (hdisj : ∀ i j, i ≠ j → a i + M i ≤ a j ∨ a j + M j ≤ a i)
    (horder : ∀ i, a₀ + M₀ ≤ a i ∨ a i + M i ≤ a₀)
    (hhigh : ∀ p ≤ N, ¬ (a₀ < p ∧ p < a₀ + M₀) →
      (∀ i, ¬ (a i < p ∧ p < a i + M i)) → ℓ (c 0) - μ + (2 * B + 2) ≤ ℓ (c p))
    {x0 x1 : V ⊕ ℕ} (ω : (cutGraph c N ℓ).Walk x0 x1)
    (hbound : ∀ t, t ≤ ω.length →
      cutLabel c ℓ (ω.getVert t) - (ℓ (c 0) - μ) ≤ 2 * B + 1)
    {i : ι} {p q : ℕ} (hpq : cutVertex c N p = cutVertex c N q)
    (hp_le : p ≤ a i) (hq_ge : a i + M i ≤ q) :
    cutVertex c N p ∉ ω.support := by
  classical
  intro hmem
  obtain ⟨t, htlen, hteq⟩ := exists_getVert_of_mem_support hmem
  have hb := hbound t htlen
  have hpN : p ≤ N := by have := (hf i).add_le; omega
  have hp_inl : cutVertex c N p = .inl (c p) := cutVertex_of_le c N hpN
  have hq_inl : cutVertex c N q = .inl (c p) := by rw [← hpq]; exact hp_inl
  have hqN := cutVertex_inl_le hq_inl
  have hcq : c q = c p := cutVertex_inl_eq hq_inl
  have hmain_no : ¬ ∃ w, w ≠ c₀ 0 ∧ cutVertex c N p = .inl (f₀ w) := by
    rintro ⟨w, hw, hpw⟩
    have hppos := block_inner_pos hf₀ hw hpw
    have hqw : cutVertex c N q = .inl (f₀ w) := by rw [← hpq]; exact hpw
    have hqpos := block_inner_pos hf₀ hw hqw
    rcases horder i with hord | hord
    · omega
    · omega
  have hgate_no : ∀ j, ¬ ∃ w, w ≠ c' j 0 ∧ cutVertex c N p = .inl (f j w) := by
    intro j hj
    rcases hj with ⟨w, hw, hpw⟩
    have hppos := block_inner_pos (hf j) hw hpw
    have hqw : cutVertex c N q = .inl (f j w) := by rw [← hpq]; exact hpw
    have hqpos := block_inner_pos (hf j) hw hqw
    by_cases hji : j = i
    · subst j
      omega
    · rcases hdisj j i hji with hle | hle <;> omega
  have hcontra_high : ∀ r : ℕ, r ≤ N →
      ¬ (a₀ < r ∧ r < a₀ + M₀) → (∀ j, ¬ (a j < r ∧ r < a j + M j)) →
      cutVertex c N r = cutVertex c N p → False := by
    intro r hrN hm hg hrootr
    have hh := hhigh r hrN hm hg
    have hlab : cutLabel c ℓ (ω.getVert t) = ℓ (c r) := by
      have h1 : ω.getVert t = cutVertex c N r := hteq.trans hrootr.symm
      rw [h1]
      change cutLabelAt c N ℓ r = ℓ (c r)
      exact cutLabelAt_of_le c N ℓ hrN
    have hHt_ge : (2 * B + 2 : ℤ) ≤ cutLabel c ℓ (ω.getVert t) - (ℓ (c 0) - μ) := by
      rw [hlab]
      omega
    omega
  by_cases hrootmain : cutVertex c N p = .inl (f₀ (c₀ 0))
  · have hrN : a₀ + M₀ ≤ N := hf₀.add_le
    have hrootr : cutVertex c N (a₀ + M₀) = cutVertex c N p := by
      rw [cutVertex_of_le c N hf₀.add_le, hf₀.apply_add M₀ le_rfl, h₀.last, hrootmain]
    refine hcontra_high (a₀ + M₀) hrN (by omega) ?_ hrootr
    intro j
    rcases horder j with hle | hle <;> omega
  · by_cases hgroot : ∃ j, cutVertex c N p = .inl (f j (c' j 0))
    · obtain ⟨j, hjroot⟩ := hgroot
      have hrN : a j ≤ N := by have := (hf j).add_le; omega
      have hrootr : cutVertex c N (a j) = cutVertex c N p := by
        have hca : c (a j) = f j (c' j 0) := by
          simpa using (hf j).apply_add 0 (Nat.zero_le _)
        rw [cutVertex_of_le c N hrN, hca, hjroot]
      refine hcontra_high (a j) hrN ?_ ?_ hrootr
      · rcases horder j with hle | hle <;> omega
      · intro l
        by_cases hlj : l = j
        · subst l
          omega
        · rcases hdisj l j hlj with hle | hle <;> omega
    · have hp_out_main : ¬ (a₀ < p ∧ p < a₀ + M₀) := by
        rintro ⟨hp1, hp2⟩
        let w := c₀ (p - a₀)
        have hwM : p - a₀ ≤ M₀ := by omega
        have hp_eq : a₀ + (p - a₀) = p := by omega
        have hcpw : c p = f₀ w := by
          dsimp [w]
          have h := hf₀.apply_add (p - a₀) hwM
          rwa [hp_eq] at h
        have hpw : cutVertex c N p = .inl (f₀ w) := by
          rw [hp_inl, hcpw]
        by_cases hw0 : w = c₀ 0
        · apply hrootmain
          rw [hpw, hw0]
        · exact hmain_no ⟨w, hw0, hpw⟩
      have hp_out_gate : ∀ j, ¬ (a j < p ∧ p < a j + M j) := by
        intro j hj
        rcases hj with ⟨hp1, hp2⟩
        let w := c' j (p - a j)
        have hwM : p - a j ≤ M j := by omega
        have hp_eq : a j + (p - a j) = p := by omega
        have hcpw : c p = f j w := by
          dsimp [w]
          have h := (hf j).apply_add (p - a j) hwM
          rwa [hp_eq] at h
        have hpw : cutVertex c N p = .inl (f j w) := by
          rw [hp_inl, hcpw]
        by_cases hw0 : w = c' j 0
        · apply hgroot
          refine ⟨j, ?_⟩
          rw [hpw, hw0]
        · exact hgate_no j ⟨w, hw0, hpw⟩
      exact hcontra_high p hpN hp_out_main hp_out_gate rfl

private lemma mapped_block_walk {W : Type*} {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f)) {x y : W ⊕ ℕ}
    (P : (cutGraph c' M (ℓ ∘ f)).Walk x y) :
    ∃ Q : (cutGraph c N ℓ).Walk (blockMap c N ℓ M a f x) (blockMap c N ℓ M a f y),
      Q.length = P.length := by
  induction P with
  | nil => exact ⟨.nil, rfl⟩
  | cons hadj P ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨(IsContourBlock.adj_blockMap h hf h' hadj).toWalk.append Q, by
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Adj.length_toWalk, hQ,
          SimpleGraph.Walk.length_cons, Nat.add_comm]⟩

private lemma dist_blockMap_le {W : Type*} {c' : ℕ → W} {M a : ℕ} {f : W → V}
    (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f)) (x y : W ⊕ ℕ) :
    (cutGraph c N ℓ).dist (blockMap c N ℓ M a f x) (blockMap c N ℓ M a f y) ≤
      (cutGraph c' M (ℓ ∘ f)).dist x y := by
  obtain ⟨P, hP⟩ := h'.connected_cutGraph.exists_walk_length_eq_dist x y
  obtain ⟨Q, hQ⟩ := mapped_block_walk h hf h' P
  calc
    (cutGraph c N ℓ).dist (blockMap c N ℓ M a f x) (blockMap c N ℓ M a f y)
        ≤ Q.length := SimpleGraph.dist_le Q
    _ = P.length := hQ
    _ = (cutGraph c' M (ℓ ∘ f)).dist x y := hP

private lemma exists_last_le {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : ∃ k, k ≤ n ∧ P k) :
    ∃ m, m ≤ n ∧ P m ∧ ∀ k, m < k → k ≤ n → ¬ P k := by
  classical
  let m := Nat.findGreatest P n
  have hspec := (Nat.findGreatest_eq_iff (P := P) (k := n) (m := m)).1 rfl
  have hmle : m ≤ n := hspec.1
  have hPm : P m := by
    by_cases hm0 : m = 0
    · have hmz : Nat.findGreatest P n = 0 := hm0
      rcases h with ⟨k, hkn, hPk⟩
      by_cases hk0 : k = 0
      · have hP0 : P 0 := by rwa [← hk0]
        simpa [hm0] using hP0
      · exfalso
        have hlt : Nat.findGreatest P n < k := by omega
        exact hspec.2.2 hlt hkn hPk
    · exact hspec.2.1 hm0
  refine ⟨m, hmle, hPm, ?_⟩
  intro k hmk hkn
  exact hspec.2.2 hmk hkn

private lemma exists_label_between_depth {W : Type*} {c' : ℕ → W} {M μ' : ℕ} {ℓ' : W → ℤ}
    (h' : IsLabelledContour c' M ℓ') (hμ' : IsDepth c' ℓ' μ') {L : ℤ}
    (hle : ℓ' (c' 0) - (μ' : ℤ) ≤ L) (hge : L ≤ ℓ' (c' 0)) :
    ∃ q ≤ M, ℓ' (c' q) = L := by
  obtain ⟨w, hw, _⟩ := exists_min_label hμ'
  obtain ⟨q, hqM, hq⟩ := h'.exists_eq w
  have hq_label : ℓ' (c' q) = ℓ' (c' 0) - (μ' : ℤ) := by
    rw [hq, hw]
  obtain ⟨r, -, hqr, hlab⟩ := exists_label_eq_between h' (Nat.zero_le q) hqM
    (p := 0) (q := q) (L := L) hge (by omega)
  exact ⟨r, hqr.trans hqM, hlab⟩

/-- **Composite slice, from the right.** Let a part of a labelled contour be confluent at its left
boundary, and let it be followed by gates, disjoint parts of the contour. Suppose that all these
parts have almost the same least label, and that the labels outside them are high. If the gates are
so many that crossing them is longer than going around through the least labels, then the cut graph
of the whole contour has the traversal property from the right. -/
theorem IsLabelledContour.isRightTraversal (h : IsLabelledContour c N ℓ) {μ : ℕ}
    (hμ : IsDepth c ℓ μ)
    {W₀ : Type*} {c₀ : ℕ → W₀} {M₀ a₀ μ₀ : ℕ} {f₀ : W₀ → V}
    (hf₀ : IsContourBlock c N c₀ M₀ a₀ f₀) (h₀ : IsLabelledContour c₀ M₀ (ℓ ∘ f₀))
    (hμ₀ : IsDepth c₀ (ℓ ∘ f₀) μ₀)
    {ι : Type*} [Fintype ι] {W : ι → Type*} {c' : ∀ i, ℕ → W i} {M a ν : ι → ℕ}
    {f : ∀ i, W i → V}
    (hf : ∀ i, IsContourBlock c N (c' i) (M i) (a i) (f i))
    (h' : ∀ i, IsLabelledContour (c' i) (M i) (ℓ ∘ f i))
    (hν : ∀ i, IsDepth (c' i) (ℓ ∘ f i) (ν i))
    (hdisj : ∀ i j, i ≠ j → a i + M i ≤ a j ∨ a j + M j ≤ a i)
    (hpos : ∀ i, a₀ + M₀ ≤ a i)
    {E H Q₀ Q B P C₁ C₂ δ m : ℕ}
    (hE₀ : ℓ (f₀ (c₀ 0)) - μ₀ ≤ ℓ (c 0) - μ + E)
    (hE : ∀ i, ℓ (f i (c' i 0)) - ν i ≤ ℓ (c 0) - μ + E)
    (hhigh : ∀ p ≤ N, ¬ (a₀ < p ∧ p < a₀ + M₀) →
      (∀ i, ¬ (a i < p ∧ p < a i + M i)) → ℓ (c 0) - μ + (2 * B + 2) ≤ ℓ (c p))
    (hEH : E ≤ H) (hHQ : H < Q) (hQ : Q₀ + E ≤ Q) (hHC : H ≤ C₁)
    (hC : 2 * H + 2 < C₂) (hP : B + C₂ ≤ P)
    (hgate : ∀ i, IsGate (c' i) (M i) (ℓ ∘ f i) (ν i) (H - E) (2 * B + 1) m)
    (hm : 2 * B + 2 < Fintype.card ι * m)
    (hconf : IsLeftConfluent c₀ M₀ (ℓ ∘ f₀) μ₀ Q₀ P C₁ C₂ δ) :
    IsRightTraversal c N ℓ μ Q B δ := by
  classical
  intro i' hi' i hQi hiB
  let lam0 : ℤ := ℓ (c 0) - (μ : ℤ)
  have hμge : 2 * B + 2 ≤ μ := by
    have hh := hhigh 0 (Nat.zero_le N) (by omega) (by intro g; omega)
    have hh' : (2 * B + 2 : ℤ) ≤ (μ : ℤ) := by
      omega
    exact_mod_cast hh'
  let root0 : ℤ := ℓ (f₀ (c₀ 0)) - (μ₀ : ℤ)
  have hlam0le_root0 : lam0 ≤ root0 := by
    obtain ⟨w, hw, _⟩ := exists_min_label hμ₀
    have hle := isDepth_le hμ (f₀ w)
    have hw' : (ℓ ∘ f₀) w = root0 := hw
    change ℓ (f₀ w) = root0 at hw'
    omega
  let e : ℕ := (root0 - lam0).toNat
  have he_cast : (e : ℤ) = root0 - lam0 := Int.toNat_of_nonneg (by omega)
  have he : (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) = ℓ (c 0) - (μ : ℤ) + (e : ℤ) := by
    have hec := he_cast
    dsimp [root0] at hec
    change ℓ (f₀ (c₀ 0)) - (μ₀ : ℤ) = ℓ (c 0) - (μ : ℤ) + (e : ℤ)
    omega
  have heE : e ≤ E := by
    have h1 : (e : ℤ) ≤ (E : ℤ) := by
      have hh := hE₀
      change ℓ (f₀ (c₀ 0)) - (μ₀ : ℤ) ≤ ℓ (c 0) - (μ : ℤ) + (E : ℤ) at hh
      have hec := he_cast
      dsimp [root0] at hec
      omega
    exact_mod_cast h1
  have hroot_eq : ℓ (f₀ (c₀ 0)) = lam0 + (e : ℤ) + (μ₀ : ℤ) := by
    have hec := he_cast
    dsimp [root0] at hec
    omega
  have hroot_height : (2 * B + 2 : ℤ) ≤ (e : ℤ) + (μ₀ : ℤ) := by
    have hh := hhigh (a₀ + M₀) (by have := hf₀.add_le; omega)
      (by omega) (by intro g; have := hpos g; omega)
    have hcM : c (a₀ + M₀) = f₀ (c₀ 0) := by
      rw [hf₀.apply_add M₀ le_rfl, h₀.last]
    rw [hcM, hroot_eq] at hh
    dsimp [lam0] at hh
    omega
  have hleft_map : ∀ j : ℕ, e ≤ j → j ≤ 2 * B + 1 →
      blockMap c N ℓ M₀ a₀ f₀ (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (j - e))) =
        cutLeft c N ℓ (μ - j) := by
    intro j hej hjB
    have hjμ : j ≤ μ := by omega
    have hjμ0 : j ≤ e + μ₀ := by
      have hrootH := hroot_height
      have hjB' : (j : ℤ) ≤ 2 * B + 1 := by exact_mod_cast hjB
      omega
    have hH : ∀ p < a₀, ℓ (c 0) - (μ : ℤ) + j < ℓ (c p) := by
      intro p hp
      have hh := hhigh p (by have := hf₀.add_le; omega)
        (by omega) (by intro g; have := hpos g; omega)
      have hjB' : (j : ℤ) ≤ 2 * B + 1 := by exact_mod_cast hjB
      omega
    exact blockMap_left_eq_cutLeft h hf₀ h₀ hμ₀ he hej hjμ0 hjμ hH
  have hE_le_i : E ≤ i := le_trans (le_trans hEH (le_of_lt hHQ)) hQi
  have he_le_i : e ≤ i := le_trans heE hE_le_i
  have hiB2 : i ≤ 2 * B + 1 := by omega
  have hLi_map : blockMap c N ℓ M₀ a₀ f₀
      (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e))) = cutLeft c N ℓ (μ - i) :=
    hleft_map i he_le_i hiB2
  have hieμ₀ : i - e ≤ μ₀ := by
    have hrH := hroot_height
    have hiB' : (i : ℤ) ≤ B := by exact_mod_cast hiB
    have hei' : (e : ℤ) ≤ i := by exact_mod_cast he_le_i
    omega
  obtain ⟨qi, hqiM, hcutqi⟩ := cutLeft_block_eq_inl h₀ hμ₀ hieμ₀
  have hLi_vertex : cutLeft c N ℓ (μ - i) = .inl (f₀ (c₀ qi)) := by
    rw [← hLi_map, hcutqi]
    rfl
  have hqi_ne : c₀ qi ≠ c₀ 0 := by
    intro hq0
    have hLroot : cutLeft c N ℓ (μ - i) = .inl (f₀ (c₀ 0)) := by
      rw [hLi_vertex, hq0]
    have hlabL := h.cutLabel_cutLeft (μ - i)
    rw [hLroot, cutLabel_inl] at hlabL
    have hiμ : i ≤ μ := by omega
    have hsub : ((μ - i : ℕ) : ℤ) = (μ : ℤ) - i := Nat.cast_sub hiμ
    rw [hsub] at hlabL
    have hrH := hroot_height
    have hiB' : (i : ℤ) ≤ B := by exact_mod_cast hiB
    rw [hroot_eq] at hlabL
    dsimp [lam0] at hlabL
    omega
  obtain ⟨pi, hpiN, hpci⟩ := h.exists_eq (f₀ (c₀ qi))
  have hpi_vertex : cutVertex c N pi = cutLeft c N ℓ (μ - i) := by
    rw [cutVertex_of_le c N hpiN, hpci, hLi_vertex]
  have hpi_inner : a₀ < pi ∧ pi < a₀ + M₀ :=
    hf₀.lt_of_apply_eq (c₀ qi) pi hqi_ne hpiN hpci
  have hi'μ : i' ≤ μ := by omega
  have hiμ : i ≤ μ := by omega
  have hRheight : cutLabel c ℓ (cutRight c N (μ - i')) - (ℓ (c 0) - (μ : ℤ)) =
      (i' : ℤ) := by
    rw [cutLabel_cutRight h]
    have hcast : ((μ - i' : ℕ) : ℤ) = (μ : ℤ) - i' := Nat.cast_sub hi'μ
    rw [hcast]
    omega
  have hLheight : cutLabel c ℓ (cutLeft c N ℓ (μ - i)) - (ℓ (c 0) - (μ : ℤ)) =
      (i : ℤ) := by
    rw [h.cutLabel_cutLeft]
    have hcast : ((μ - i : ℕ) : ℤ) = (μ : ℤ) - i := Nat.cast_sub hiμ
    rw [hcast]
    omega
  have hRge : -1 ≤ cutLabel c ℓ (cutRight c N (μ - i')) - (ℓ (c 0) - (μ : ℤ)) := by
    rw [hRheight]
    have : (0 : ℤ) ≤ (i' : ℤ) := by exact_mod_cast Nat.zero_le i'
    omega
  have hLge : -1 ≤ cutLabel c ℓ (cutLeft c N ℓ (μ - i)) - (ℓ (c 0) - (μ : ℤ)) := by
    rw [hLheight]
    have : (0 : ℤ) ≤ (i : ℤ) := by exact_mod_cast Nat.zero_le i
    omega
  have hdist_int : (((cutGraph c N ℓ).dist (cutRight c N (μ - i'))
      (cutLeft c N ℓ (μ - i)) : ℕ) : ℤ) ≤ (i' : ℤ) + i + 2 := by
    have hd := dist_upper_of_heights h hμ hRge hLge
    rw [hRheight, hLheight] at hd
    exact hd
  have hdist_nat : (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
      (cutLeft c N ℓ (μ - i)) ≤ i' + i + 2 := by
    have hcast : ((i' + i + 2 : ℕ) : ℤ) = (i' : ℤ) + i + 2 := by
      push_cast
      rfl
    have h' : (((cutGraph c N ℓ).dist (cutRight c N (μ - i'))
        (cutLeft c N ℓ (μ - i)) : ℕ) : ℤ) ≤ ((i' + i + 2 : ℕ) : ℤ) := by
      rw [hcast]
      exact hdist_int
    exact_mod_cast h'
  obtain ⟨ω, hω⟩ := h.connected_cutGraph.exists_walk_length_eq_dist
    (cutRight c N (μ - i')) (cutLeft c N ℓ (μ - i))
  let Ht : ℕ → ℤ := fun t => cutLabel c ℓ (ω.getVert t) - (ℓ (c 0) - (μ : ℤ))
  have hω_le : ω.length ≤ i' + i + 2 := by
    rw [hω]
    exact hdist_nat
  have hgeod : ∀ t, t ≤ ω.length → -1 ≤ Ht t ∧ Ht t ≤ 2 * B + 1 := by
    intro t ht
    have hb := geodesic_height_bounds h hRheight hLheight hdist_int ω hω ht
    have hb2 : Ht t ≤ (i : ℤ) + i' + 1 := hb.2
    have hiB' : (i : ℤ) ≤ B := by exact_mod_cast hiB
    have hi'B' : (i' : ℤ) ≤ B := by exact_mod_cast hi'
    constructor
    · exact hb.1
    · omega
  have hex_low : ∃ t, t ≤ ω.length ∧ Ht t ≤ (H : ℤ) := by
    by_contra hnone
    push Not at hnone
    have hcard : Fintype.card ι * m ≤ ω.length := by
      refine IsContourBlock.card_mul_le_length h hf h' hdisj ω ?_ ?_ ?_ ?_ ?_
      · intro g
        refine ⟨N + (μ - i'), ?_, rfl⟩
        have := (hf g).add_le
        omega
      · intro g
        refine ⟨pi, ?_, hpi_vertex⟩
        have hg := hpos g
        omega
      · intro g p q hp_le hq_ge hpq hmem
        have horder : ∀ j, a₀ + M₀ ≤ a j ∨ a j + M j ≤ a₀ :=
          fun j => Or.inl (hpos j)
        exact common_vertex_not_mem_support h₀ hf₀ hf hdisj horder hhigh ω
          (fun t ht => (hgeod t ht).2) hpq hp_le hq_ge hmem
      · intro g p hp_lt hmem
        have hpN : p ≤ N := by have := (hf g).add_le; omega
        have hp_inl : cutVertex c N p = .inl (c p) := cutVertex_of_le c N hpN
        obtain ⟨t, htlen, hteq⟩ := exists_getVert_of_mem_support hmem
        have hgt := hnone t htlen
        dsimp [Ht] at hgt
        rw [hteq, hp_inl] at hgt
        change (H : ℤ) < ℓ (c p) - lam0 at hgt
        obtain ⟨q0, hq0M, hq0lab⟩ := exists_label_of_depth (h' g) (hν g) (t := 0) (Nat.zero_le _)
        refine ⟨a g + q0, by omega, by omega, ?_⟩
        have hck : ℓ (c (a g + q0)) = (ℓ ∘ f g) (c' g q0) := by
          rw [(hf g).apply_add q0 hq0M]
          rfl
        have hroot_g : ℓ (c (a g)) = (ℓ ∘ f g) (c' g 0) := by
          have h := (hf g).apply_add 0 (Nat.zero_le _)
          simpa using congrArg ℓ h
        have hgate_le : (ℓ ∘ f g) (c' g q0) ≤ ℓ (c 0) - (μ : ℤ) + (E : ℤ) := by
          have hq0' : (ℓ ∘ f g) (c' g q0) = (ℓ ∘ f g) (c' g 0) - (ν g : ℤ) := by
            simpa using hq0lab
          rw [hq0']
          change ℓ (f g (c' g 0)) - (ν g : ℤ) ≤ ℓ (c 0) - (μ : ℤ) + (E : ℤ)
          exact hE g
        rw [hck]
        have hEH' : (E : ℤ) ≤ (H : ℤ) := by exact_mod_cast hEH
        dsimp [lam0] at hgt
        omega
      · intro g r r' hr1 hr1' hrv hrv'
        obtain ⟨v, hvmem, hvlab⟩ := hrv
        obtain ⟨v', hv'mem, hv'lab⟩ := hrv'
        obtain ⟨tv, htvlen, htveq⟩ := exists_getVert_of_mem_support hvmem
        obtain ⟨tv', htv'len, htv'eq⟩ := exists_getVert_of_mem_support hv'mem
        have hroot_g : ℓ (c (a g)) = (ℓ ∘ f g) (c' g 0) := by
          have h := (hf g).apply_add 0 (Nat.zero_le _)
          simpa using congrArg ℓ h
        have hgate_le : ℓ (f g (c' g 0)) - (ν g : ℤ) ≤ lam0 + (E : ℤ) := by
          have hgE := hE g
          change ℓ (f g (c' g 0)) - (ν g : ℤ) ≤ ℓ (c 0) - (μ : ℤ) + (E : ℤ) at hgE
          dsimp [lam0]
          exact hgE
        have hgate_ge : lam0 ≤ ℓ (f g (c' g 0)) - (ν g : ℤ) := by
          obtain ⟨w, hw, _⟩ := exists_min_label (hν g)
          have hglob := isDepth_le hμ (f g w)
          have hw' : (ℓ ∘ f g) w = (ℓ ∘ f g) (c' g 0) - (ν g : ℤ) := hw
          change ℓ (f g w) = ℓ (f g (c' g 0)) - (ν g : ℤ) at hw'
          omega
        have hv_gt : (H : ℤ) < cutLabel c ℓ v - lam0 := by
          have h := hnone tv htvlen
          dsimp [Ht] at h
          rw [htveq] at h
          exact h
        have hv'_gt : (H : ℤ) < cutLabel c ℓ v' - lam0 := by
          have h := hnone tv' htv'len
          dsimp [Ht] at h
          rw [htv'eq] at h
          exact h
        have hv_up : cutLabel c ℓ v - lam0 ≤ 2 * B + 1 := by
          have h := (hgeod tv htvlen).2
          dsimp [Ht] at h
          rw [htveq] at h
          exact h
        have hv'_up : cutLabel c ℓ v' - lam0 ≤ 2 * B + 1 := by
          have h := (hgeod tv' htv'len).2
          dsimp [Ht] at h
          rw [htv'eq] at h
          exact h
        have hvlab' : cutLabel c ℓ v = ℓ (f g (c' g 0)) - (r : ℤ) := by
          rw [hvlab, hroot_g]
          rfl
        have hv'lab' : cutLabel c ℓ v' = ℓ (f g (c' g 0)) - (r' : ℤ) := by
          rw [hv'lab, hroot_g]
          rfl
        have hr_le : r ≤ ν g := by
          have hHE' : (E : ℤ) ≤ (H : ℤ) := by exact_mod_cast hEH
          have : ((H : ℤ) - E) < (ν g : ℤ) - r := by
            omega
          have hnon : 0 < ((ν g : ℤ) - r) := by omega
          omega
        have hr'_le : r' ≤ ν g := by
          have hHE' : (E : ℤ) ≤ (H : ℤ) := by exact_mod_cast hEH
          have : ((H : ℤ) - E) < (ν g : ℤ) - r' := by
            omega
          omega
        let i'g : ℕ := ν g - r
        let ig : ℕ := ν g - r'
        have hi'g_cast : (i'g : ℤ) = (ν g : ℤ) - r := Nat.cast_sub hr_le
        have hig_cast : (ig : ℤ) = (ν g : ℤ) - r' := Nat.cast_sub hr'_le
        have hi'g_low : H - E ≤ i'g := by
          have hHE' : (E : ℤ) ≤ (H : ℤ) := by exact_mod_cast hEH
          have hHEcast : ((H - E : ℕ) : ℤ) = (H : ℤ) - E := Nat.cast_sub hEH
          have : ((H - E : ℕ) : ℤ) < (i'g : ℤ) := by
            rw [hHEcast, hi'g_cast]
            omega
          omega
        have hig_low : H - E ≤ ig := by
          have hHEcast : ((H - E : ℕ) : ℤ) = (H : ℤ) - E := Nat.cast_sub hEH
          have : ((H - E : ℕ) : ℤ) < (ig : ℤ) := by
            rw [hHEcast, hig_cast]
            omega
          omega
        have hi'g_up : i'g ≤ 2 * B + 1 := by
          have : (i'g : ℤ) ≤ 2 * B + 1 := by
            rw [hi'g_cast]
            omega
          exact_mod_cast this
        have hig_up : ig ≤ 2 * B + 1 := by
          have : (ig : ℤ) ≤ 2 * B + 1 := by
            rw [hig_cast]
            omega
          exact_mod_cast this
        have hgdist := hgate g i'g ig hi'g_low hi'g_up hig_low hig_up
        have hsubr : ν g - i'g = r := by omega
        have hsubr' : ν g - ig = r' := by omega
        rwa [hsubr, hsubr'] at hgdist
    have hle_i : i' + i + 2 ≤ 2 * B + 2 := by omega
    have hle2 : Fintype.card ι * m ≤ 2 * B + 2 :=
      le_trans hcard (le_trans hω_le hle_i)
    omega

  obtain ⟨t, htlen, htlow⟩ := hex_low
  have hPex : ∃ k, k ≤ ω.length ∧ Ht k ≤ (H : ℤ) := ⟨t, htlen, htlow⟩
  rcases exists_last_le hPex with ⟨T, hTrest⟩
  have hTle : T ≤ ω.length := hTrest.1
  have hTlow : Ht T ≤ (H : ℤ) := hTrest.2.1
  have hTmax : ∀ k, T < k → k ≤ ω.length → ¬ Ht k ≤ (H : ℤ) := hTrest.2.2
  have hTgt : ∀ n, T < n → n ≤ ω.length → (H : ℤ) < Ht n := by
    intro n hTn hnlen
    have hnot := hTmax n hTn hnlen
    omega
  have hTlt : T < ω.length := by
    by_contra hnot
    have hge : ω.length ≤ T := Nat.le_of_not_gt hnot
    have hTeq : T = ω.length := le_antisymm hTle hge
    have hwend : ω.getVert ω.length = cutLeft c N ℓ (μ - i) := ω.getVert_length
    have hHend : Ht ω.length = (i : ℤ) := by
      dsimp [Ht]
      rw [hwend, hLheight]
    rw [hTeq] at hTlow
    have hHi : (H : ℤ) < (i : ℤ) := by
      have h1 : (Q : ℤ) ≤ i := by exact_mod_cast hQi
      have h2 : (H : ℤ) < Q := by exact_mod_cast hHQ
      omega
    omega
  have hroot_label_high : lam0 + (2 * B + 2 : ℤ) ≤ ℓ (f₀ (c₀ 0)) := by
    rw [hroot_eq]
    have hrH := hroot_height
    omega
  have hQ0e_le_Q : Q₀ + e ≤ Q := le_trans (Nat.add_le_add_left heE Q₀) hQ
  have hQ0e_le_i : Q₀ + e ≤ i := le_trans hQ0e_le_Q hQi
  have hQ0e_le_B2 : Q₀ + e ≤ 2 * B + 1 := by omega
  have hleft_Q : blockMap c N ℓ M₀ a₀ f₀
      (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - Q₀)) = cutLeft c N ℓ (μ - (Q₀ + e)) := by
    have h := hleft_map (Q₀ + e) (by omega) hQ0e_le_B2
    have hsub : Q₀ + e - e = Q₀ := by omega
    rwa [hsub] at h
  have hco_nat :
      (cutGraph c N ℓ).dist (cutRight c N (μ - i')) (cutLeft c N ℓ (μ - (Q₀ + e))) +
          (i - (Q₀ + e)) ≤
        (cutGraph c N ℓ).dist (cutRight c N (μ - i')) (cutLeft c N ℓ (μ - i)) + δ := by
    by_cases hns : ∃ s, T ≤ s ∧ s ≤ ω.length ∧
        ¬ ∃ w, w ≠ c₀ 0 ∧ ω.getVert s = .inl (f₀ w)
    · obtain ⟨s0, hTs0, hs0le, hs0not⟩ := hns
      rcases exists_last_le
        (P := fun k => ¬ ∃ w, w ≠ c₀ 0 ∧ ω.getVert k = .inl (f₀ w))
        (⟨s0, hs0le, hs0not⟩) with ⟨s, hsrest⟩
      have hsle : s ≤ ω.length := hsrest.1
      have hsnot : ¬ ∃ w, w ≠ c₀ 0 ∧ ω.getVert s = .inl (f₀ w) := hsrest.2.1
      have hsmax : ∀ k, s < k → k ≤ ω.length →
          ¬ (¬ ∃ w, w ≠ c₀ 0 ∧ ω.getVert k = .inl (f₀ w)) := hsrest.2.2
      have hs_ge_s0 : s0 ≤ s := by
        by_contra hlt
        have hlt' : s < s0 := Nat.lt_of_not_ge hlt
        exact hsmax s0 hlt' hs0le hs0not
      have hTs : T ≤ s := le_trans hTs0 hs_ge_s0
      have hL_in : ∃ w, w ≠ c₀ 0 ∧ ω.getVert ω.length = .inl (f₀ w) := by
        rw [ω.getVert_length]
        exact ⟨c₀ qi, hqi_ne, hLi_vertex⟩
      have hs_lt : s < ω.length := by
        by_contra hnot
        have hse : s = ω.length := le_antisymm hsle (Nat.le_of_not_gt hnot)
        have hL_in_s : ∃ w, w ≠ c₀ 0 ∧ ω.getVert s = .inl (f₀ w) := by
          rwa [← hse] at hL_in
        exact hsnot hL_in_s
      have hafter : ∀ k, s < k → k ≤ ω.length →
          ∃ w, w ≠ c₀ 0 ∧ ω.getVert k = .inl (f₀ w) := by
        intro k hsk hkle
        by_contra hnot
        exact hsmax k hsk hkle hnot
      let x := ω.getVert s
      let z := ω.getVert (s + 1)
      have hxle : s ≤ ω.length := le_of_lt hs_lt
      have hxheight := hgeod s hxle
      have hx_after : ∀ p, cutVertex c N p = x → a₀ + M₀ < p := by
        intro p hp
        by_cases hpN : p ≤ N
        · by_contra hnot
          have hple : p ≤ a₀ + M₀ := le_of_not_gt hnot
          have hp_inl : cutVertex c N p = .inl (c p) := cutVertex_of_le c N hpN
          have hx_inl : x = .inl (c p) := hp.symm.trans hp_inl
          have hp_out_main : ¬ (a₀ < p ∧ p < a₀ + M₀) := by
            rintro ⟨hp1, hp2⟩
            let w := c₀ (p - a₀)
            have hwM : p - a₀ ≤ M₀ := by omega
            have hp_eq : a₀ + (p - a₀) = p := by omega
            have hcpw : c p = f₀ w := by
              dsimp [w]
              have h := hf₀.apply_add (p - a₀) hwM
              rwa [hp_eq] at h
            have hxw : x = .inl (f₀ w) := by
              rw [hx_inl, hcpw]
            by_cases hw0 : w = c₀ 0
            · have hrootx : x = .inl (f₀ (c₀ 0)) := by rw [hxw, hw0]
              have hlabx : cutLabel c ℓ x = ℓ (f₀ (c₀ 0)) := by
                rw [hrootx, cutLabel_inl]
              have hHtx : Ht s = ℓ (f₀ (c₀ 0)) - lam0 := by
                dsimp [Ht, x]
                rw [hlabx]
              have := hxheight.2
              omega
            · exact hsnot ⟨w, hw0, hxw⟩
          have hp_out_gate : ∀ g, ¬ (a g < p ∧ p < a g + M g) := by
            intro g hg
            have hgpos := hpos g
            omega
          have hh := hhigh p hpN hp_out_main hp_out_gate
          have hlabx : cutLabel c ℓ x = ℓ (c p) := by
            rw [hx_inl, cutLabel_inl]
          have hHtx : Ht s = ℓ (c p) - lam0 := by
            dsimp [Ht, x]
            rw [hlabx]
          have := hxheight.2
          omega
        · have hNle : N ≤ p := le_of_lt (Nat.lt_of_not_ge hpN)
          have := hf₀.add_le
          omega
      obtain ⟨wz, hwz, hz_in : z = .inl (f₀ wz)⟩ := hafter (s + 1) (by omega) (by omega)
      have hadj_s : (cutGraph c N ℓ).Adj x z := ω.adj_getVert_succ (i := s) hs_lt
      obtain ⟨r, hr1, hx_block, hadj_r_wz⟩ := IsContourBlock.entry_aux h hf₀ h₀
        (x := x) (y := z) hx_after hwz hz_in hadj_s
      let u : ℤ := (μ₀ : ℤ) - (r : ℤ)
      have hroot_comp : (ℓ ∘ f₀) (c₀ 0) = lam0 + (e : ℤ) + (μ₀ : ℤ) := by
        have hhe : (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) = lam0 + (e : ℤ) := by
          simpa [lam0] using he
        omega
      have hxlab : cutLabel c ℓ x = lam0 + (e : ℤ) + u := by
        rw [hx_block, IsContourBlock.cutLabel_blockMap h hf₀ h₀,
          cutLabel_cutRight h₀ r]
        change (ℓ ∘ f₀) (c₀ 0) - (r : ℤ) = lam0 + (e : ℤ) + ((μ₀ : ℤ) - (r : ℤ))
        omega
      have hLin_pre : innerPre c₀ f₀ (ω.getVert ω.length) = c₀ qi := by
        apply innerPre_eq_of hf₀.injective hqi_ne
        rw [ω.getVert_length]
        exact hLi_vertex
      obtain ⟨Pseg, hPseg⟩ := mapped_inner_segment h hf₀ h₀ ω
        (s := s + 1) (e := ω.length) (by omega) le_rfl
        (fun k hk1 hk2 => hafter k (by omega) hk2)
      have hpre_z : innerPre c₀ f₀ z = wz := innerPre_eq_of hf₀.injective hwz hz_in
      have hstart_eq : (Sum.inl (innerPre c₀ f₀ (ω.getVert (s + 1))) : W₀ ⊕ ℕ) = .inl wz := by
        rw [show ω.getVert (s + 1) = z from rfl, hpre_z]
      have hend_eq : (Sum.inl (innerPre c₀ f₀ (ω.getVert ω.length)) : W₀ ⊕ ℕ) =
          cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e)) := by
        rw [hLin_pre, hcutqi]
      let Pseg' := Pseg.copy hstart_eq hend_eq
      have hdist_seg : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (.inl wz)
          (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e))) ≤ ω.length - (s + 1) := by
        have h := SimpleGraph.dist_le Pseg'
        rw [SimpleGraph.Walk.length_copy, hPseg] at h
        exact h
      have hdist_rz : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (cutRight c₀ M₀ r) (.inl wz) ≤ 1 := by
        have h := SimpleGraph.dist_le hadj_r_wz.toWalk
        simpa using h
      have hupper_suffix : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (cutRight c₀ M₀ r)
          (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e))) ≤ ω.length - s := by
        have htri : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (cutRight c₀ M₀ r)
            (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e))) ≤
              (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (cutRight c₀ M₀ r) (.inl wz) +
                (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (.inl wz)
                  (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e))) :=
          h₀.connected_cutGraph.dist_triangle
        omega
      have htargetQ0 : Q₀ ≤ i - e := by omega
      have htargetP : i - e ≤ P := by
        have hBP : B + C₂ ≤ P := hP
        omega
      have hupper_imposs : ¬ ((C₁ : ℤ) ≤ u) := by
        intro huC
        have hconf_lower : ((i - e : ℕ) : ℤ) + (C₂ : ℤ) ≤
            u + (((cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (cutRight c₀ M₀ r)
              (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e))) : ℕ) : ℤ) := by
          by_cases huP : u ≤ (P : ℤ)
          · have hu_nonneg : 0 ≤ u := by
              have hC1 : (0 : ℤ) ≤ C₁ := by exact_mod_cast Nat.zero_le C₁
              omega
            let uN : ℕ := u.toNat
            have huN : (uN : ℤ) = u := Int.toNat_of_nonneg hu_nonneg
            have huC1 : C₁ ≤ uN := by
              have : (C₁ : ℤ) ≤ (uN : ℤ) := by rw [huN]; exact huC
              exact_mod_cast this
            have huP' : uN ≤ P := by
              have : (uN : ℤ) ≤ P := by rw [huN]; exact huP
              exact_mod_cast this
            have hdistconf := hconf.add_le_dist uN (i - e) huC1 huP' htargetQ0 htargetP
            have hparam : μ₀ - uN = r := by
              have huval : (uN : ℤ) = (μ₀ : ℤ) - r := by
                simpa [u] using huN
              omega
            rw [hparam] at hdistconf
            have hdistconf' : ((i - e : ℕ) : ℤ) + (C₂ : ℤ) ≤
                (uN : ℤ) + (((cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (cutRight c₀ M₀ r)
                  (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e))) : ℕ) : ℤ) := by
              exact_mod_cast hdistconf
            rwa [huN] at hdistconf'
          · have huPgt : (P : ℤ) < u := lt_of_not_ge huP
            have hdist_nonneg : (0 : ℤ) ≤
                (((cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (cutRight c₀ M₀ r)
                  (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e))) : ℕ) : ℤ) := by
              exact_mod_cast Nat.zero_le _
            have hieB' : ((i - e : ℕ) : ℤ) ≤ B := by
              have : i - e ≤ B := by omega
              exact_mod_cast this
            have hBP' : (B : ℤ) + (C₂ : ℤ) ≤ P := by exact_mod_cast hP
            omega
        let wpre := (ω.drop T).take (s - T)
        have hwpre_len : wpre.length = s - T := by
          dsimp [wpre]
          rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
          have hle' : s - T ≤ ω.length - T := by omega
          rw [min_eq_left hle']
        have hstart : (ω.drop T).getVert 0 = ω.getVert T := by
          rw [SimpleGraph.Walk.drop_getVert]
          congr 1
        have hend : (ω.drop T).getVert (s - T) = ω.getVert s := by
          rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hTs]
        have hdist_pre : (cutGraph c N ℓ).dist (ω.getVert T) x ≤ s - T := by
          have h := SimpleGraph.dist_le wpre
          have h' : (cutGraph c N ℓ).dist (ω.getVert T) (ω.getVert s) ≤ wpre.length := by
            simpa [hstart, hend] using h
          simpa [hwpre_len, x] using h'
        have hlip_pre : |cutLabel c ℓ (ω.getVert T) - cutLabel c ℓ x| ≤
            ((s - T : ℕ) : ℤ) := by
          have hh := h.abs_cutLabel_sub_le_dist (ω.getVert T) x
          have hdist_cast : (((cutGraph c N ℓ).dist (ω.getVert T) x : ℕ) : ℤ) ≤
              ((s - T : ℕ) : ℤ) := by exact_mod_cast hdist_pre
          exact le_trans hh hdist_cast
        have hdiff_le : (e : ℤ) + u - (H : ℤ) ≤ ((s - T : ℕ) : ℤ) := by
          have hneg := neg_le_abs (cutLabel c ℓ (ω.getVert T) - cutLabel c ℓ x)
          have hle := le_trans hneg hlip_pre
          have hlab_y : cutLabel c ℓ (ω.getVert T) = lam0 + Ht T := by
            dsimp [Ht]
            omega
          rw [hxlab, hlab_y] at hle
          omega
        have hs_lower : (((cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (cutRight c₀ M₀ r)
            (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e))) : ℕ) : ℤ) ≤
              ((ω.length - s : ℕ) : ℤ) := by exact_mod_cast hupper_suffix
        have hsplit : ((ω.length - T : ℕ) : ℤ) =
            ((s - T : ℕ) : ℤ) + ((ω.length - s : ℕ) : ℤ) := by
          have hnat : ω.length - T = (s - T) + (ω.length - s) := by omega
          exact_mod_cast hnat
        have hdrop_len : ((ω.length - T : ℕ) : ℤ) = (ω.length : ℤ) - T := Nat.cast_sub hTle
        have hlower : (i : ℤ) + (C₂ : ℤ) - (H : ℤ) ≤ (ω.length : ℤ) - T := by
          rw [← hdrop_len, hsplit]
          omega
        have hdist_y_end : (((cutGraph c N ℓ).dist (ω.getVert T)
            (cutLeft c N ℓ (μ - i)) : ℕ) : ℤ) ≤ (H : ℤ) + i + 2 := by
          have hd := dist_upper_of_heights h hμ (hgeod T hTle).1 hLge
          have hlab_y : cutLabel c ℓ (ω.getVert T) - (ℓ (c 0) - (μ : ℤ)) = Ht T := by
            dsimp [Ht]
          rw [hlab_y, hLheight] at hd
          omega
        have hdrop_eq : ω.length - T =
            (cutGraph c N ℓ).dist (ω.getVert T) (cutLeft c N ℓ (μ - i)) := by
          have hdrop := SimpleGraph.length_eq_dist_of_subwalk hω
            (SimpleGraph.Walk.isSubwalk_drop ω T)
          rw [SimpleGraph.Walk.drop_length] at hdrop
          exact hdrop
        have hdrop_le : ((ω.length : ℤ) - T) ≤ (H : ℤ) + i + 2 := by
          have hd := hdist_y_end
          rw [← hdrop_eq, hdrop_len] at hd
          exact hd
        have hC' : (2 : ℤ) * H + 2 < C₂ := by exact_mod_cast hC
        omega
      have hult : u < (C₁ : ℤ) := lt_of_not_ge hupper_imposs
      have hlowcond : cutLabel c₀ (ℓ ∘ f₀) (cutRight c₀ M₀ r) ≤
          (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) + (C₁ : ℤ) := by
        rw [cutLabel_cutRight h₀]
        have hhe : (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) = lam0 + (e : ℤ) := by
          simpa [lam0] using he
        omega
      have hdist_add := hconf.dist_add_le (cutRight c₀ M₀ r) (i - e)
        hlowcond htargetQ0 htargetP
      have hsub_eq : i - e - Q₀ = i - (Q₀ + e) := by omega
      rw [hsub_eq] at hdist_add
      have hdist_Q : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (cutRight c₀ M₀ r)
          (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - Q₀)) + (i - (Q₀ + e)) ≤
            (ω.length - s) + δ := by
        have h1 := hdist_add
        have h2 := hupper_suffix
        omega
      have hpref_dist : (cutGraph c N ℓ).dist (cutRight c N (μ - i')) x ≤ s := by
        have htake := SimpleGraph.dist_le (ω.take s)
        have hlen : (ω.take s).length = s := by
          rw [SimpleGraph.Walk.take_length]
          exact min_eq_left (le_of_lt hs_lt)
        simpa [hlen] using htake
      have hdist_x_LQ : (cutGraph c N ℓ).dist x
          (cutLeft c N ℓ (μ - (Q₀ + e))) ≤
            (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (cutRight c₀ M₀ r)
              (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - Q₀)) := by
        have h := dist_blockMap_le h hf₀ h₀ (cutRight c₀ M₀ r)
          (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - Q₀))
        rwa [← hx_block, hleft_Q] at h
      have htri_main : (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
          (cutLeft c N ℓ (μ - (Q₀ + e))) ≤
            (cutGraph c N ℓ).dist (cutRight c N (μ - i')) x +
              (cutGraph c N ℓ).dist x (cutLeft c N ℓ (μ - (Q₀ + e))) :=
        h.connected_cutGraph.dist_triangle
      have hwlen : ω.length = (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
          (cutLeft c N ℓ (μ - i)) := hω
      have hle_aux : (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
          (cutLeft c N ℓ (μ - (Q₀ + e))) + (i - (Q₀ + e)) ≤ s + (ω.length - s + δ) := by
        omega
      have hsadd : s + (ω.length - s) = ω.length := Nat.add_sub_of_le hsle
      omega
    · have hall_inner : ∀ k, T ≤ k → k ≤ ω.length →
          ∃ w, w ≠ c₀ 0 ∧ ω.getVert k = .inl (f₀ w) := by
        intro k hTk hkle
        by_contra hnot
        exact hns ⟨k, hTk, hkle, hnot⟩
      obtain ⟨wy, hwy, hy_in⟩ := hall_inner T le_rfl hTle
      obtain ⟨Pseg, hPseg⟩ := mapped_inner_segment h hf₀ h₀ ω
        (s := T) (e := ω.length) hTle le_rfl hall_inner
      have hpre_y : innerPre c₀ f₀ (ω.getVert T) = wy :=
        innerPre_eq_of hf₀.injective hwy hy_in
      have hLin_pre : innerPre c₀ f₀ (ω.getVert ω.length) = c₀ qi := by
        apply innerPre_eq_of hf₀.injective hqi_ne
        rw [ω.getVert_length]
        exact hLi_vertex
      have hstart_eq : (Sum.inl (innerPre c₀ f₀ (ω.getVert T)) : W₀ ⊕ ℕ) = .inl wy := by
        rw [hpre_y]
      have hend_eq : (Sum.inl (innerPre c₀ f₀ (ω.getVert ω.length)) : W₀ ⊕ ℕ) =
          cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e)) := by
        rw [hLin_pre]
        exact hcutqi.symm
      let Pseg' := Pseg.copy hstart_eq hend_eq
      have hdist_seg : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (.inl wy)
          (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - (i - e))) ≤ ω.length - T := by
        have h := SimpleGraph.dist_le Pseg'
        rw [SimpleGraph.Walk.length_copy, hPseg] at h
        exact h
      have htargetQ0 : Q₀ ≤ i - e := by omega
      have htargetP : i - e ≤ P := by
        have hBP : B + C₂ ≤ P := hP
        omega
      have hlowcond : cutLabel c₀ (ℓ ∘ f₀) (.inl (innerPre c₀ f₀ (ω.getVert T))) ≤
          (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) + (C₁ : ℤ) := by
        have hpre : (.inl (innerPre c₀ f₀ (ω.getVert T)) : W₀ ⊕ ℕ) = .inl wy := by
          rw [hpre_y]
        rw [hpre, cutLabel_inl]
        have hwylab : (ℓ ∘ f₀) wy = cutLabel c ℓ (ω.getVert T) := by
          rw [hy_in]
          rfl
        rw [hwylab]
        have hlab_y : cutLabel c ℓ (ω.getVert T) = lam0 + Ht T := by
          dsimp [Ht]
          omega
        have hhe : (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) = lam0 + (e : ℤ) := by
          simpa [lam0] using he
        have hHtT : Ht T ≤ (C₁ : ℤ) := by
          have hH := hTlow
          have hHC' : (H : ℤ) ≤ C₁ := by exact_mod_cast hHC
          omega
        have he_nonneg : (0 : ℤ) ≤ (e : ℤ) := by exact_mod_cast Nat.zero_le e
        rw [hlab_y]
        omega
      have hdist_add := hconf.dist_add_le (.inl (innerPre c₀ f₀ (ω.getVert T)))
        (i - e) hlowcond htargetQ0 htargetP
      have hsub_eq : i - e - Q₀ = i - (Q₀ + e) := by omega
      rw [hsub_eq] at hdist_add
      have hpref_dist : (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
          (ω.getVert T) ≤ T := by
        have htake := SimpleGraph.dist_le (ω.take T)
        have hlen : (ω.take T).length = T := by
          rw [SimpleGraph.Walk.take_length]
          exact min_eq_left hTle
        simpa [hlen] using htake
      have hy_block : blockMap c N ℓ M₀ a₀ f₀ (.inl (innerPre c₀ f₀ (ω.getVert T))) =
          ω.getVert T := by
        change .inl (f₀ (innerPre c₀ f₀ (ω.getVert T))) = ω.getVert T
        rw [hpre_y]
        exact hy_in.symm
      have hdist_y_LQ : (cutGraph c N ℓ).dist (ω.getVert T)
          (cutLeft c N ℓ (μ - (Q₀ + e))) ≤
            (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (.inl (innerPre c₀ f₀ (ω.getVert T)))
              (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - Q₀)) := by
        have h := dist_blockMap_le h hf₀ h₀ (.inl (innerPre c₀ f₀ (ω.getVert T)))
          (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - Q₀))
        rwa [hy_block, hleft_Q] at h
      rw [hpre_y] at hdist_y_LQ
      have htri_main : (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
          (cutLeft c N ℓ (μ - (Q₀ + e))) ≤
            (cutGraph c N ℓ).dist (cutRight c N (μ - i')) (ω.getVert T) +
              (cutGraph c N ℓ).dist (ω.getVert T) (cutLeft c N ℓ (μ - (Q₀ + e))) :=
        h.connected_cutGraph.dist_triangle
      have hdist_Q' : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist (.inl wy)
          (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - Q₀)) + (i - (Q₀ + e)) ≤
            (ω.length - T) + δ := by
        have h1 := hdist_add
        rw [show innerPre c₀ f₀ (ω.getVert T) = wy from hpre_y] at h1
        omega
      have hle_aux : (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
          (cutLeft c N ℓ (μ - (Q₀ + e))) + (i - (Q₀ + e)) ≤ T + (ω.length - T + δ) := by
        omega
      have hTadd : T + (ω.length - T) = ω.length := Nat.add_sub_of_le hTle
      have hwlen : ω.length = (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
          (cutLeft c N ℓ (μ - i)) := hω
      omega
  have hLQdist : (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - (Q₀ + e)))
      (cutLeft c N ℓ (μ - Q)) = Q - (Q₀ + e) := by
    have h := h.dist_cutLeft (μ - (Q₀ + e)) (μ - Q)
    have hcast1 : ((μ - (Q₀ + e) : ℕ) : ℤ) = (μ : ℤ) - (Q₀ + e) :=
      Nat.cast_sub (by omega)
    have hcast2 : ((μ - Q : ℕ) : ℤ) = (μ : ℤ) - Q := Nat.cast_sub (by omega)
    rw [hcast1, hcast2] at h
    have hdiff : (μ : ℤ) - (Q₀ + e) - ((μ : ℤ) - Q) = (Q : ℤ) - (Q₀ + e) := by omega
    rw [hdiff] at h
    have hd_int : (((cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - (Q₀ + e)))
        (cutLeft c N ℓ (μ - Q)) : ℕ) : ℤ) = ((Q - (Q₀ + e) : ℕ) : ℤ) := by
      rw [h, Nat.cast_sub hQ0e_le_Q]
      exact abs_of_nonneg (by exact_mod_cast Nat.zero_le _)
    exact_mod_cast hd_int
  have htri_final : (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
      (cutLeft c N ℓ (μ - Q)) ≤
        (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
          (cutLeft c N ℓ (μ - (Q₀ + e))) + (Q - (Q₀ + e)) := by
    have htri : (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
        (cutLeft c N ℓ (μ - Q)) ≤
          (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
            (cutLeft c N ℓ (μ - (Q₀ + e))) +
            (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - (Q₀ + e)))
              (cutLeft c N ℓ (μ - Q)) :=
      h.connected_cutGraph.dist_triangle
    omega
  have hsumsub : i - Q + (Q - (Q₀ + e)) = i - (Q₀ + e) := by omega
  calc
    (cutGraph c N ℓ).dist (cutRight c N (μ - i')) (cutLeft c N ℓ (μ - Q)) + (i - Q)
        ≤ ((cutGraph c N ℓ).dist (cutRight c N (μ - i'))
            (cutLeft c N ℓ (μ - (Q₀ + e))) + (Q - (Q₀ + e))) + (i - Q) := by omega
    _ = (cutGraph c N ℓ).dist (cutRight c N (μ - i'))
          (cutLeft c N ℓ (μ - (Q₀ + e))) + (i - (Q₀ + e)) := by omega
    _ ≤ (cutGraph c N ℓ).dist (cutRight c N (μ - i')) (cutLeft c N ℓ (μ - i)) + δ := hco_nat

private lemma right_end_argument
    {W₀ : Type*} {c₀ : ℕ → W₀} {M₀ a₀ μ₀ : ℕ} {f₀ : W₀ → V}
    (h : IsLabelledContour c N ℓ) (hf₀ : IsContourBlock c N c₀ M₀ a₀ f₀)
    (h₀ : IsLabelledContour c₀ M₀ (ℓ ∘ f₀))
    {μ Q₀ P C₁ C₂ δ e i' i : ℕ}
    (hconf : IsRightConfluent c₀ M₀ (ℓ ∘ f₀) μ₀ Q₀ P C₁ C₂ δ)
    (hmapQ : blockMap c N ℓ M₀ a₀ f₀ (cutRight c₀ M₀ (μ₀ - Q₀)) =
      cutRight c N (μ - (Q₀ + e)))
    (hQ0 : Q₀ ≤ i - e) (hP : i - e ≤ P) (hQ0e_le_i : Q₀ + e ≤ i)
    {y : W₀ ⊕ ℕ}
    (hy_low : cutLabel c₀ (ℓ ∘ f₀) y ≤ (ℓ ∘ f₀) (c₀ 0) - μ₀ + C₁)
    {n₁ n₂ : ℕ}
    (hpre : (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
      (blockMap c N ℓ M₀ a₀ f₀ y) ≤ n₁)
    (hsuf : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist y
      (cutRight c₀ M₀ (μ₀ - (i - e))) ≤ n₂) :
    (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
        (cutRight c N (μ - (Q₀ + e))) + (i - (Q₀ + e)) ≤ n₁ + n₂ + δ := by
  have hdist_add := hconf.dist_add_le y (i - e) hy_low hQ0 hP
  have hsub_eq : i - e - Q₀ = i - (Q₀ + e) := by omega
  rw [hsub_eq] at hdist_add
  have hdist_Q : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist y
      (cutRight c₀ M₀ (μ₀ - Q₀)) + (i - (Q₀ + e)) ≤ n₂ + δ := by
    omega
  have hmap_le := dist_blockMap_le h hf₀ h₀ y (cutRight c₀ M₀ (μ₀ - Q₀))
  rw [hmapQ] at hmap_le
  have htri : (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
      (cutRight c N (μ - (Q₀ + e))) ≤
        (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
          (blockMap c N ℓ M₀ a₀ f₀ y) +
        (cutGraph c N ℓ).dist (blockMap c N ℓ M₀ a₀ f₀ y)
          (cutRight c N (μ - (Q₀ + e))) :=
    h.connected_cutGraph.dist_triangle
  omega

private lemma gate_edge_to_main_left
    {W₀ : Type*} {c₀ : ℕ → W₀} {M₀ a₀ μ₀ : ℕ} {f₀ : W₀ → V}
    {ι : Type*} {W : ι → Type*} {c' : ∀ i, ℕ → W i} {M a : ι → ℕ}
    {f : ∀ i, W i → V} {μ B e u : ℕ}
    (_h : IsLabelledContour c N ℓ) (hf₀ : IsContourBlock c N c₀ M₀ a₀ f₀)
    (h₀ : IsLabelledContour c₀ M₀ (ℓ ∘ f₀)) (hμ₀ : IsDepth c₀ (ℓ ∘ f₀) μ₀)
    (hf : ∀ i, IsContourBlock c N (c' i) (M i) (a i) (f i))
    (_hdisj : ∀ i j, i ≠ j → a i + M i ≤ a j ∨ a j + M j ≤ a i)
    (hpos : ∀ i, a i + M i ≤ a₀)
    (_hhigh : ∀ p ≤ N, ¬ (a₀ < p ∧ p < a₀ + M₀) →
      (∀ i, ¬ (a i < p ∧ p < a i + M i)) →
      ℓ (c 0) - μ + (2 * B + 2) ≤ ℓ (c p))
    (hroot_high : ℓ (c 0) - μ + (2 * B + 2 : ℤ) ≤ ℓ (f₀ (c₀ 0)))
    {g : ι} {wg : W g} (hwg : wg ≠ c' g 0)
    {x z : V ⊕ ℕ} (hx : x = .inl (f g wg))
    (hzgood : IsGoodVertex c₀ f₀ B μ z)
    (_hz_notgate : ¬ ∃ j w, w ≠ c' j 0 ∧ z = .inl (f j w))
    (he : (ℓ ∘ f₀) (c₀ 0) - μ₀ = ℓ (c 0) - μ + e)
    (hroot_height : (2 * B + 2 : ℤ) ≤ (e : ℤ) + μ₀)
    (hue : (u : ℤ) + e = cutLabel c ℓ z - (ℓ (c 0) - μ))
    (hz_up : cutLabel c ℓ z - (ℓ (c 0) - μ) ≤ 2 * B + 1)
    (hadj : (cutGraph c N ℓ).Adj x z) :
    ∃ w0 : W₀, w0 ≠ c₀ 0 ∧ z = .inl (f₀ w0) ∧
      goodPre c₀ f₀ μ μ₀ e z = cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - u) := by
  classical
  have hx_before : ∀ p, cutVertex c N p = x → p < a₀ := by
    intro p hp
    have hp_in := block_inner_pos (hf g) hwg (by rwa [hx] at hp)
    have := hpos g
    omega
  have hz_after : ∀ p, cutVertex c N p = z → a₀ < p := by
    intro p hp
    rcases hzgood with ⟨w, hw, hzw⟩ | ⟨s, hzs, _, _⟩
    · have hw' : cutVertex c N p = .inl (f₀ w) := by rw [hp, hzw]
      exact (block_inner_pos hf₀ hw hw').1
    · have hp_inr : p = N + s + 1 := by
        have hps : cutVertex c N p = .inr s := by rw [hp, hzs]
        exact cutVertex_inr_iff_local.1 hps
      have := hf₀.add_le
      omega
  obtain ⟨i, j, harc, hend⟩ := hadj
  have hix : cutVertex c N i = x := by
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1
    · have := hx_before j h2
      have := hz_after i h1
      have := harc.1
      omega
  have hjz : cutVertex c N j = z := by
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · have := hx_before j h2
      have := hz_after i h1
      have := harc.1
      omega
  have hi_a0 : i < a₀ := hx_before i hix
  have hj_a0 : a₀ < j := hz_after j hjz
  have hlab_i : cutLabelAt c N ℓ i = cutLabel c ℓ x := by
    rw [cutLabelAt, hix]
  have hlab_j : cutLabelAt c N ℓ j = cutLabel c ℓ z := by
    rw [cutLabelAt, hjz]
  have harc_lab : cutLabelAt c N ℓ j = cutLabelAt c N ℓ i - 1 := harc.2.1
  have hlab_rel : cutLabel c ℓ x = cutLabel c ℓ z + 1 := by omega
  have harc_ge : ∀ k, i ≤ k → k < j → cutLabel c ℓ z + 1 ≤ cutLabelAt c N ℓ k := by
    intro k hik hkj
    have h := harc.2.2 k hik hkj
    omega
  let L : ℤ := cutLabel c ℓ z
  have hL_upper : L ≤ ℓ (c 0) - (μ : ℤ) + (2 * B + 1) := by
    dsimp [L]
    omega
  have hL_lower : ℓ (c 0) - (μ : ℤ) + (e : ℤ) ≤ L := by
    dsimp [L]
    omega
  have hL_root : L ≤ ℓ (f₀ (c₀ 0)) := by
    have hroot : ℓ (f₀ (c₀ 0)) = ℓ (c 0) - (μ : ℤ) + (e : ℤ) + (μ₀ : ℤ) := by
      have h : (ℓ ∘ f₀) (c₀ 0) = ℓ (c 0) - (μ : ℤ) + (e : ℤ) + (μ₀ : ℤ) := by
        have hh := he
        omega
      simpa [Function.comp_apply] using h
    rw [hroot]
    have hu := hue
    have hrootH := hroot_height
    have hup := hz_up
    omega
  have hle_block : (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) ≤ L := by
    have h := he
    change (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) = ℓ (c 0) - (μ : ℤ) + (e : ℤ) at h
    rw [h]
    exact hL_lower
  have hge_block : L ≤ (ℓ ∘ f₀) (c₀ 0) := by
    simpa [Function.comp_apply] using hL_root
  obtain ⟨qm, hqmM, hqmlab⟩ := exists_label_between_depth h₀ hμ₀ hle_block hge_block
  let pm := a₀ + qm
  have hpmN : pm ≤ N := by have := hf₀.add_le; omega
  have hpm_lab : cutLabelAt c N ℓ pm = L := by
    dsimp [pm]
    rw [cutLabelAt_of_le c N ℓ hpmN, hf₀.apply_add qm hqmM]
    exact hqmlab
  have hpm_gt_i : i < pm := by dsimp [pm]; omega
  have hj_le_pm : j ≤ pm := by
    by_contra hnot
    have hpmj : pm < j := Nat.lt_of_not_ge hnot
    have hge1 := harc_ge pm (le_of_lt hpm_gt_i) hpmj
    rw [hpm_lab] at hge1
    dsimp [L] at hge1
    omega
  have hj_lt_end : j < a₀ + M₀ := by
    have hj_le_M : j ≤ a₀ + M₀ := by dsimp [pm] at hj_le_pm; omega
    rcases eq_or_lt_of_le hj_le_M with heq | hlt
    · exfalso
      have hrootM : c (a₀ + M₀) = f₀ (c₀ 0) := by
        rw [hf₀.apply_add M₀ le_rfl, h₀.last]
      have hlab_end : cutLabelAt c N ℓ (a₀ + M₀) = ℓ (f₀ (c₀ 0)) := by
        rw [cutLabelAt_of_le c N ℓ hf₀.add_le, hrootM]
      have hlab_j_end : cutLabelAt c N ℓ j = ℓ (f₀ (c₀ 0)) := by
        rw [heq]
        exact hlab_end
      have hrootH := hroot_high
      have hup := hz_up
      omega
    · exact hlt
  let q0 := j - a₀
  have hq0M : q0 ≤ M₀ := by dsimp [q0]; omega
  have hq0pos : 0 < q0 := by dsimp [q0]; omega
  have hz_inl : z = .inl (f₀ (c₀ q0)) := by
    have hjN : j ≤ N := by have := hf₀.add_le; omega
    rw [← hjz, cutVertex_of_le c N hjN]
    congr 2
    have hj_eq : a₀ + q0 = j := by dsimp [q0]; omega
    rw [← hj_eq, hf₀.apply_add q0 hq0M]
  let w0 := c₀ q0
  have hz_inl_w : z = .inl (f₀ w0) := hz_inl
  have hw0_ne : w0 ≠ c₀ 0 := by
    intro hw0root
    have hlab_root : L = ℓ (f₀ (c₀ 0)) := by
      dsimp [L]
      rw [hz_inl_w, hw0root, cutLabel_inl]
    have hrootH := hroot_high
    have hup := hz_up
    omega
  have hblock_lab_q : cutLabelAt c₀ M₀ (ℓ ∘ f₀) q0 = L := by
    rw [block_cutLabelAt_eq hf₀ hq0M]
    have hj_eq : a₀ + q0 = j := by dsimp [q0]; omega
    rw [hj_eq]
    exact hlab_j
  have hcutLeft_eq : cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - u) = .inl w0 := by
    let S' : Set ℕ := {p | cutLabelAt c₀ M₀ (ℓ ∘ f₀) p =
      (ℓ ∘ f₀) (c₀ 0) - ((μ₀ - u : ℕ) : ℤ)}
    have htarget : ℓ (f₀ (c₀ 0)) - ((μ₀ - u : ℕ) : ℤ) = L := by
      have hroot : ℓ (f₀ (c₀ 0)) = ℓ (c 0) - (μ : ℤ) + (e : ℤ) + (μ₀ : ℤ) := by
        have h : (ℓ ∘ f₀) (c₀ 0) = ℓ (c 0) - (μ : ℤ) + (e : ℤ) + (μ₀ : ℤ) := by
          have hh := he
          omega
        simpa [Function.comp_apply] using h
      rw [Nat.cast_sub (by omega : u ≤ μ₀), hroot]
      have := hue
      omega
    have hq0_mem : q0 ∈ S' := by
      dsimp [S']
      rw [htarget]
      exact hblock_lab_q
    have hsInf : sInf S' = q0 := by
      apply le_antisymm
      · exact Nat.sInf_le hq0_mem
      · refine le_csInf ⟨q0, hq0_mem⟩ ?_
        intro p hp
        by_contra hlt
        have hpq : p < q0 := Nat.lt_of_not_ge hlt
        have hpM : p ≤ M₀ := by omega
        have hp_lab : cutLabelAt c₀ M₀ (ℓ ∘ f₀) p = L := by
          have hpl := hp
          dsimp [S'] at hpl
          rw [htarget] at hpl
          exact hpl
        have hwhole_lab : cutLabelAt c N ℓ (a₀ + p) = L := by
          rw [← block_cutLabelAt_eq hf₀ hpM]
          exact hp_lab
        have ha0p_ge : i ≤ a₀ + p := by omega
        have ha0p_lt : a₀ + p < j := by dsimp [q0] at hpq; omega
        have hge1 := harc_ge (a₀ + p) ha0p_ge ha0p_lt
        rw [hwhole_lab] at hge1
        omega
    unfold cutLeft
    rw [show {p : ℕ | cutLabelAt c₀ M₀ (ℓ ∘ f₀) p =
        (ℓ ∘ f₀) (c₀ 0) - ((μ₀ - u : ℕ) : ℤ)} = S' from rfl]
    rw [hsInf, cutVertex_of_le c₀ M₀ hq0M]
  have hgoodPre : goodPre c₀ f₀ μ μ₀ e z = .inl w0 := by
    rw [hz_inl_w]
    have hspec : innerPre c₀ f₀ (.inl (f₀ w0)) = w0 :=
      innerPre_eq_of hf₀.injective hw0_ne rfl
    change (Sum.inl (innerPre c₀ f₀ (.inl (f₀ w0))) : W₀ ⊕ ℕ) = .inl w0
    rw [hspec]
  refine ⟨w0, hw0_ne, hz_inl, ?_⟩
  rw [hgoodPre, hcutLeft_eq]

/-- **Composite slice, from the left.** The same when the gates come before a part of the contour
that is confluent at its right boundary; one more gate is needed. -/
theorem IsLabelledContour.isLeftTraversal (h : IsLabelledContour c N ℓ) {μ : ℕ}
    (hμ : IsDepth c ℓ μ)
    {W₀ : Type*} {c₀ : ℕ → W₀} {M₀ a₀ μ₀ : ℕ} {f₀ : W₀ → V}
    (hf₀ : IsContourBlock c N c₀ M₀ a₀ f₀) (h₀ : IsLabelledContour c₀ M₀ (ℓ ∘ f₀))
    (hμ₀ : IsDepth c₀ (ℓ ∘ f₀) μ₀)
    {ι : Type*} [Fintype ι] {W : ι → Type*} {c' : ∀ i, ℕ → W i} {M a ν : ι → ℕ}
    {f : ∀ i, W i → V}
    (hf : ∀ i, IsContourBlock c N (c' i) (M i) (a i) (f i))
    (h' : ∀ i, IsLabelledContour (c' i) (M i) (ℓ ∘ f i))
    (hν : ∀ i, IsDepth (c' i) (ℓ ∘ f i) (ν i))
    (hdisj : ∀ i j, i ≠ j → a i + M i ≤ a j ∨ a j + M j ≤ a i)
    (hpos : ∀ i, a i + M i ≤ a₀)
    {E H Q₀ Q B P C₁ C₂ δ m : ℕ}
    (hE₀ : ℓ (f₀ (c₀ 0)) - μ₀ ≤ ℓ (c 0) - μ + E)
    (hE : ∀ i, ℓ (f i (c' i 0)) - ν i ≤ ℓ (c 0) - μ + E)
    (hhigh : ∀ p ≤ N, ¬ (a₀ < p ∧ p < a₀ + M₀) →
      (∀ i, ¬ (a i < p ∧ p < a i + M i)) → ℓ (c 0) - μ + (2 * B + 2) ≤ ℓ (c p))
    (hEH : E ≤ H) (hHQ : H < Q) (hQ : Q₀ + E ≤ Q) (hHC : H ≤ C₁)
    (hC : 2 * H + 2 < C₂) (hP : B + C₂ ≤ P)
    (hgate : ∀ i, IsGate (c' i) (M i) (ℓ ∘ f i) (ν i) (H - E) (2 * B + 1) m)
    (hm : 2 * B + 2 < (Fintype.card ι - 1) * m)
    (hconf : IsRightConfluent c₀ M₀ (ℓ ∘ f₀) μ₀ Q₀ P C₁ C₂ δ) :
    IsLeftTraversal c N ℓ μ Q B δ := by
  classical
  intro i' hi' i hQi hiB
  let lam0 : ℤ := ℓ (c 0) - (μ : ℤ)
  have hμge : 2 * B + 2 ≤ μ := by
    have hh := hhigh 0 (Nat.zero_le N) (by omega) (by intro g; omega)
    have hh' : (2 * B + 2 : ℤ) ≤ (μ : ℤ) := by omega
    exact_mod_cast hh'
  let root0 : ℤ := ℓ (f₀ (c₀ 0)) - (μ₀ : ℤ)
  have hlam0le_root0 : lam0 ≤ root0 := by
    obtain ⟨w, hw, _⟩ := exists_min_label hμ₀
    have hle := isDepth_le hμ (f₀ w)
    have hw' : (ℓ ∘ f₀) w = root0 := hw
    change ℓ (f₀ w) = root0 at hw'
    omega
  let e : ℕ := (root0 - lam0).toNat
  have he_cast : (e : ℤ) = root0 - lam0 := Int.toNat_of_nonneg (by omega)
  have he : (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) = ℓ (c 0) - (μ : ℤ) + (e : ℤ) := by
    have hec := he_cast
    dsimp [root0] at hec
    change ℓ (f₀ (c₀ 0)) - (μ₀ : ℤ) = ℓ (c 0) - (μ : ℤ) + (e : ℤ)
    omega
  have heE : e ≤ E := by
    have h1 : (e : ℤ) ≤ (E : ℤ) := by
      have hh := hE₀
      change ℓ (f₀ (c₀ 0)) - (μ₀ : ℤ) ≤ ℓ (c 0) - (μ : ℤ) + (E : ℤ) at hh
      have hec := he_cast
      dsimp [root0] at hec
      omega
    exact_mod_cast h1
  have hroot_eq : ℓ (f₀ (c₀ 0)) = lam0 + (e : ℤ) + (μ₀ : ℤ) := by
    have hec := he_cast
    dsimp [root0] at hec
    omega
  have hroot_height : (2 * B + 2 : ℤ) ≤ (e : ℤ) + (μ₀ : ℤ) := by
    have hh := hhigh (a₀ + M₀) (by have := hf₀.add_le; omega)
      (by omega) (by intro g; have := hpos g; omega)
    have hcM : c (a₀ + M₀) = f₀ (c₀ 0) := by
      rw [hf₀.apply_add M₀ le_rfl, h₀.last]
    rw [hcM, hroot_eq] at hh
    dsimp [lam0] at hh
    omega
  have hright_map : ∀ j : ℕ, e ≤ j → j ≤ 2 * B + 1 →
      blockMap c N ℓ M₀ a₀ f₀ (cutRight c₀ M₀ (μ₀ - (j - e))) =
        cutRight c N (μ - j) := by
    intro j hej hjB
    have hjμ : j ≤ μ := by omega
    have hjμ0 : j ≤ e + μ₀ := by
      have hrootH := hroot_height
      have hjB' : (j : ℤ) ≤ 2 * B + 1 := by exact_mod_cast hjB
      omega
    apply blockMap_right_to_cutRight h hf₀ h₀ he hej hjμ0 hjμ
    intro p hp1 hp2
    have hh := hhigh p hp2
      (by rintro ⟨_, h2⟩; omega)
      (by intro g; have := hpos g; omega)
    have hjB' : (j : ℤ) ≤ 2 * B + 1 := by exact_mod_cast hjB
    omega
  have hroot_g_high : ∀ j, lam0 + (2 * B + 2 : ℤ) ≤ ℓ (f j (c' j 0)) := by
    intro j
    have hh := hhigh (a j) (by have := (hf j).add_le; omega)
      (by rintro ⟨_, h2⟩; have := hpos j; omega)
      (by
        intro l
        by_cases hlj : l = j
        · subst l
          omega
        · rcases hdisj l j hlj with hle | hle <;> omega)
    have hroot : ℓ (c (a j)) = ℓ (f j (c' j 0)) := by
      have h := (hf j).apply_add 0 (Nat.zero_le _)
      simpa using congrArg ℓ h
    rw [hroot] at hh
    exact hh
  have hMpos : ∀ j, 0 < M j := by
    intro j
    by_contra hnot
    have hM0 : M j = 0 := by omega
    have hν0 : ν j = 0 := by
      obtain ⟨w, hw⟩ := (hν j).1
      obtain ⟨q, hqM, hq⟩ := (h' j).exists_eq w
      have hq0 : q = 0 := by omega
      subst q
      have hweq : (ℓ ∘ f j) w = (ℓ ∘ f j) (c' j 0) := by rw [← hq]
      change (ℓ ∘ f j) w = (ℓ ∘ f j) (c' j 0) - (ν j : ℤ) at hw
      rw [hweq] at hw
      omega
    have hhighj := hroot_g_high j
    have hEj := hE j
    change ℓ (f j (c' j 0)) - (ν j : ℤ) ≤ ℓ (c 0) - (μ : ℤ) + (E : ℤ) at hEj
    rw [hν0] at hEj
    have hHltB : H < B := lt_of_lt_of_le hHQ (le_trans hQi hiB)
    dsimp [lam0] at hhighj
    omega
  have hcard2 : 2 ≤ Fintype.card ι := by
    by_contra hnot
    have hle : Fintype.card ι ≤ 1 := by omega
    have hz : Fintype.card ι - 1 = 0 := by omega
    have : (Fintype.card ι - 1) * m = 0 := by rw [hz]; simp
    omega
  obtain ⟨g1⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let im := Finset.univ.image a
  have himne : im.Nonempty :=
    ⟨a g1, Finset.mem_image.mpr ⟨g1, Finset.mem_univ g1, rfl⟩⟩
  let Mmin := im.min' himne
  have hMmin_mem : Mmin ∈ im := Finset.min'_mem im himne
  obtain ⟨g0, -, hg0eq⟩ := Finset.mem_image.mp hMmin_mem
  have hg0_min : ∀ j, a g0 ≤ a j := by
    intro j
    have hmem : a j ∈ im := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hle := Finset.min'_le im (a j) hmem
    omega
  have hg0_before : ∀ j, j ≠ g0 → a g0 + M g0 ≤ a j := by
    intro j hj
    rcases hdisj g0 j (fun h => hj h.symm) with hle | hle
    · exact hle
    · have hMj := hMpos j
      have := hg0_min j
      omega
  have hE_le_i : E ≤ i := le_trans (le_trans hEH (le_of_lt hHQ)) hQi
  have hieμ₀ : i - e ≤ μ₀ := by
    have hrH := hroot_height
    have hiB' : (i : ℤ) ≤ B := by exact_mod_cast hiB
    have hei' : (e : ℤ) ≤ i := by exact_mod_cast (le_trans heE hE_le_i)
    omega
  have hi'μ : i' ≤ μ := by omega
  have hiμ : i ≤ μ := by omega
  have hLheight : cutLabel c ℓ (cutLeft c N ℓ (μ - i')) - (ℓ (c 0) - (μ : ℤ)) =
      (i' : ℤ) := by
    rw [h.cutLabel_cutLeft]
    have hcast : ((μ - i' : ℕ) : ℤ) = (μ : ℤ) - i' := Nat.cast_sub hi'μ
    rw [hcast]
    omega
  have hRheight : cutLabel c ℓ (cutRight c N (μ - i)) - (ℓ (c 0) - (μ : ℤ)) =
      (i : ℤ) := by
    rw [cutLabel_cutRight h]
    have hcast : ((μ - i : ℕ) : ℤ) = (μ : ℤ) - i := Nat.cast_sub hiμ
    rw [hcast]
    omega
  have hLge : -1 ≤ cutLabel c ℓ (cutLeft c N ℓ (μ - i')) - (ℓ (c 0) - (μ : ℤ)) := by
    rw [hLheight]
    have : (0 : ℤ) ≤ (i' : ℤ) := by exact_mod_cast Nat.zero_le i'
    omega
  have hRge : -1 ≤ cutLabel c ℓ (cutRight c N (μ - i)) - (ℓ (c 0) - (μ : ℤ)) := by
    rw [hRheight]
    have : (0 : ℤ) ≤ (i : ℤ) := by exact_mod_cast Nat.zero_le i
    omega
  have hdist_int : (((cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
      (cutRight c N (μ - i)) : ℕ) : ℤ) ≤ (i' : ℤ) + i + 2 := by
    have hd := dist_upper_of_heights h hμ hLge hRge
    rw [hLheight, hRheight] at hd
    exact hd
  have hdist_nat : (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
      (cutRight c N (μ - i)) ≤ i' + i + 2 := by
    have hcast : ((i' + i + 2 : ℕ) : ℤ) = (i' : ℤ) + i + 2 := by push_cast; rfl
    have h' : (((cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
        (cutRight c N (μ - i)) : ℕ) : ℤ) ≤ ((i' + i + 2 : ℕ) : ℤ) := by
      rw [hcast]; exact hdist_int
    exact_mod_cast h'
  obtain ⟨ω, hω⟩ := h.connected_cutGraph.exists_walk_length_eq_dist
    (cutLeft c N ℓ (μ - i')) (cutRight c N (μ - i))
  let Ht : ℕ → ℤ := fun t => cutLabel c ℓ (ω.getVert t) - (ℓ (c 0) - (μ : ℤ))
  have hω_le : ω.length ≤ i' + i + 2 := by rw [hω]; exact hdist_nat
  have hgeod : ∀ t, t ≤ ω.length → -1 ≤ Ht t ∧ Ht t ≤ 2 * B + 1 := by
    intro t ht
    have hb := geodesic_height_bounds h hLheight hRheight hdist_int ω hω ht
    have hb2 : Ht t ≤ (i : ℤ) + i' + 1 := hb.2
    have hiB' : (i : ℤ) ≤ B := by exact_mod_cast hiB
    have hi'B' : (i' : ℤ) ≤ B := by exact_mod_cast hi'
    constructor
    · exact hb.1
    · omega
  have hex_low : ∃ t, t ≤ ω.length ∧ Ht t ≤ (H : ℤ) := by
    by_contra hnone
    push Not at hnone
    have hstart_height : Ht 0 = (i' : ℤ) := by
      dsimp [Ht]
      rw [ω.getVert_zero]
      exact hLheight
    have hi'_gt_H : (H : ℤ) < (i' : ℤ) := by
      have h := hnone 0 (Nat.zero_le _)
      rwa [hstart_height] at h
    have hi'_gt_E : E < i' := by
      have hH : (H : ℤ) < i' := hi'_gt_H
      have hEH' : (E : ℤ) ≤ H := by exact_mod_cast hEH
      have : (E : ℤ) < i' := by omega
      exact_mod_cast this
    -- L i' lies strictly inside gate g0
    have hgate_min_le : (ℓ ∘ f g0) (c' g0 0) - (ν g0 : ℤ) ≤ lam0 + (E : ℤ) := by
      have h := hE g0
      change ℓ (f g0 (c' g0 0)) - (ν g0 : ℤ) ≤ ℓ (c 0) - (μ : ℤ) + (E : ℤ) at h
      dsimp [lam0]
      exact h
    have hgate_root_high : lam0 + (2 * B + 2 : ℤ) ≤ (ℓ ∘ f g0) (c' g0 0) := by
      have h := hroot_g_high g0
      change lam0 + (2 * B + 2 : ℤ) ≤ ℓ (f g0 (c' g0 0)) at h
      exact h
    have hL_in_gate : ∃ q ≤ M g0, (ℓ ∘ f g0) (c' g0 q) = lam0 + (i' : ℤ) := by
      apply exists_label_between_depth (h' g0) (hν g0)
      · have hE' : (E : ℤ) < i' := by exact_mod_cast hi'_gt_E
        omega
      · have hi'B : (i' : ℤ) ≤ B := by exact_mod_cast hi'
        omega
    obtain ⟨qg, hqgM, hqglab⟩ := hL_in_gate
    let S : Set ℕ := {p | cutLabelAt c N ℓ p = lam0 + (i' : ℤ)}
    have hS_non : S.Nonempty := by
      refine ⟨a g0 + qg, ?_⟩
      dsimp [S]
      rw [cutLabelAt_of_le c N ℓ (by have := (hf g0).add_le; omega),
        (hf g0).apply_add qg hqgM]
      exact hqglab
    let p0 := sInf S
    have hp0_mem : p0 ∈ S := Nat.sInf_mem hS_non
    have hqg_memS : a g0 + qg ∈ S := by
      dsimp [S]
      rw [cutLabelAt_of_le c N ℓ (by have := (hf g0).add_le; omega),
        (hf g0).apply_add qg hqgM]
      exact hqglab
    have hp0_le : p0 ≤ a g0 + qg := Nat.sInf_le hqg_memS
    have hp0_ge : a g0 ≤ p0 := by
      by_contra hnot
      have hp_lt : p0 < a g0 := Nat.lt_of_not_ge hnot
      have hpN : p0 ≤ N := by have := (hf g0).add_le; omega
      have hp_not_main : ¬ (a₀ < p0 ∧ p0 < a₀ + M₀) := by
        rintro ⟨_, h2⟩
        have hposg := hpos g0
        omega
      have hp_not_gates : ∀ j, ¬ (a j < p0 ∧ p0 < a j + M j) := by
        intro j
        by_cases hj : j = g0
        · subst j; omega
        · have hgj := hg0_before j hj
          omega
      have hh := hhigh p0 hpN hp_not_main hp_not_gates
      have hlab := hp0_mem
      dsimp [S] at hlab
      rw [cutLabelAt_of_le c N ℓ hpN] at hlab
      have hi'B : (i' : ℤ) ≤ B := by exact_mod_cast hi'
      omega
    have hp0_lt : p0 < a g0 + M g0 := by
      have hle : p0 ≤ a g0 + M g0 := hp0_le.trans (by omega)
      have hne : p0 ≠ a g0 + M g0 := by
        intro heq
        have hlab := hp0_mem
        dsimp [S] at hlab
        rw [heq, cutLabelAt_of_le c N ℓ (hf g0).add_le] at hlab
        have hrootM : c (a g0 + M g0) = f g0 (c' g0 0) := by
          rw [(hf g0).apply_add (M g0) le_rfl, (h' g0).last]
        rw [hrootM] at hlab
        have hhighroot := hroot_g_high g0
        have hi'B : (i' : ℤ) ≤ B := by exact_mod_cast hi'
        dsimp [lam0] at hhighroot hlab
        omega
      omega
    have hp0_gt : a g0 < p0 := lt_of_le_of_ne hp0_ge (by
      intro heq
      have hlab := hp0_mem
      dsimp [S] at hlab
      rw [← heq, cutLabelAt_of_le c N ℓ (by have := (hf g0).add_le; omega)] at hlab
      have hroot0 : c (a g0) = f g0 (c' g0 0) := by
        have h := (hf g0).apply_add 0 (Nat.zero_le _)
        simpa using h
      rw [hroot0] at hlab
      have hhighroot := hroot_g_high g0
      have hi'B : (i' : ℤ) ≤ B := by exact_mod_cast hi'
      dsimp [lam0] at hhighroot hlab
      omega)
    have hp0_cutLeft : cutLeft c N ℓ (μ - i') = cutVertex c N p0 := by
      unfold cutLeft
      congr 1
      have hcast : ((μ - i' : ℕ) : ℤ) = (μ : ℤ) - i' := Nat.cast_sub hi'μ
      rw [hcast]
      have hlab : ℓ (c 0) - ((μ : ℤ) - i') = lam0 + (i' : ℤ) := by
        dsimp [lam0]
        omega
      rw [hlab]
    -- apply card_mul_le_length to reversed walk and all gates except g0
    have hcard : Fintype.card {j : ι // j ≠ g0} * m ≤ ω.reverse.length := by
      refine IsContourBlock.card_mul_le_length h
        (fun j : {j : ι // j ≠ g0} => hf j.1)
        (fun j : {j : ι // j ≠ g0} => h' j.1)
        (by intro j k hjk; exact hdisj j.1 k.1 (fun heq => hjk (Subtype.ext heq)))
        ω.reverse ?_ ?_ ?_ ?_ ?_
      · intro j
        refine ⟨N + (μ - i), ?_, rfl⟩
        have := (hf j.1).add_le
        omega
      · intro j
        refine ⟨p0, ?_, ?_⟩
        · have hbefore := hg0_before j.1 j.2
          omega
        · exact hp0_cutLeft.symm
      · intro j p q hp_le hq_ge hpq hmem
        have horder : ∀ l, a₀ + M₀ ≤ a l ∨ a l + M l ≤ a₀ := fun l => Or.inr (hpos l)
        have hn := common_vertex_not_mem_support h₀ hf₀ hf hdisj horder hhigh ω
          (fun t ht => (hgeod t ht).2) hpq hp_le hq_ge
        exact hn (by simpa using hmem)
      · intro j p hp_lt hmem
        have hpN : p ≤ N := by have := (hf j.1).add_le; omega
        have hp_inl : cutVertex c N p = .inl (c p) := cutVertex_of_le c N hpN
        have hmemω : cutVertex c N p ∈ ω.support := by simpa using hmem
        obtain ⟨t, htlen, hteq⟩ := exists_getVert_of_mem_support hmemω
        have hgt := hnone t htlen
        dsimp [Ht] at hgt
        rw [hteq, hp_inl] at hgt
        change (H : ℤ) < ℓ (c p) - lam0 at hgt
        obtain ⟨q0, hq0M, hq0lab⟩ :=
          exists_label_of_depth (h' j.1) (hν j.1) (t := 0) (Nat.zero_le _)
        refine ⟨a j.1 + q0, by omega, by omega, ?_⟩
        have hck : ℓ (c (a j.1 + q0)) = (ℓ ∘ f j.1) (c' j.1 q0) := by
          rw [(hf j.1).apply_add q0 hq0M]
          rfl
        have hroot_j : ℓ (c (a j.1)) = (ℓ ∘ f j.1) (c' j.1 0) := by
          have h := (hf j.1).apply_add 0 (Nat.zero_le _)
          simpa using congrArg ℓ h
        have hgate_le : (ℓ ∘ f j.1) (c' j.1 q0) ≤ ℓ (c 0) - (μ : ℤ) + (E : ℤ) := by
          have hq0' : (ℓ ∘ f j.1) (c' j.1 q0) =
              (ℓ ∘ f j.1) (c' j.1 0) - (ν j.1 : ℤ) := by simpa using hq0lab
          rw [hq0']
          have hEj := hE j.1
          change ℓ (f j.1 (c' j.1 0)) - (ν j.1 : ℤ) ≤ ℓ (c 0) - (μ : ℤ) + (E : ℤ) at hEj
          exact hEj
        rw [hck]
        have hEH' : (E : ℤ) ≤ (H : ℤ) := by exact_mod_cast hEH
        dsimp [lam0] at hgt
        omega
      · intro j r r' hr1 hr1' hrv hrv'
        obtain ⟨v, hvmem, hvlab⟩ := hrv
        obtain ⟨v', hv'mem, hv'lab⟩ := hrv'
        have hvmemω : v ∈ ω.support := by simpa using hvmem
        have hv'memω : v' ∈ ω.support := by simpa using hv'mem
        obtain ⟨tv, htvlen, htveq⟩ := exists_getVert_of_mem_support hvmemω
        obtain ⟨tv', htv'len, htv'eq⟩ := exists_getVert_of_mem_support hv'memω
        have hroot_j : ℓ (c (a j.1)) = (ℓ ∘ f j.1) (c' j.1 0) := by
          have h := (hf j.1).apply_add 0 (Nat.zero_le _)
          simpa using congrArg ℓ h
        have hgate_le : ℓ (f j.1 (c' j.1 0)) - (ν j.1 : ℤ) ≤ lam0 + (E : ℤ) := by
          have h := hE j.1
          change ℓ (f j.1 (c' j.1 0)) - (ν j.1 : ℤ) ≤ ℓ (c 0) - (μ : ℤ) + (E : ℤ) at h
          dsimp [lam0]
          exact h
        have hgate_ge : lam0 ≤ ℓ (f j.1 (c' j.1 0)) - (ν j.1 : ℤ) := by
          obtain ⟨w, hw, _⟩ := exists_min_label (hν j.1)
          have hglob := isDepth_le hμ (f j.1 w)
          have hw' : (ℓ ∘ f j.1) w = (ℓ ∘ f j.1) (c' j.1 0) - (ν j.1 : ℤ) := hw
          change ℓ (f j.1 w) = ℓ (f j.1 (c' j.1 0)) - (ν j.1 : ℤ) at hw'
          omega
        have hv_gt : (H : ℤ) < cutLabel c ℓ v - lam0 := by
          have h := hnone tv htvlen
          dsimp [Ht] at h
          rw [htveq] at h
          exact h
        have hv'_gt : (H : ℤ) < cutLabel c ℓ v' - lam0 := by
          have h := hnone tv' htv'len
          dsimp [Ht] at h
          rw [htv'eq] at h
          exact h
        have hv_up : cutLabel c ℓ v - lam0 ≤ 2 * B + 1 := by
          have h := (hgeod tv htvlen).2
          dsimp [Ht] at h
          rw [htveq] at h
          exact h
        have hv'_up : cutLabel c ℓ v' - lam0 ≤ 2 * B + 1 := by
          have h := (hgeod tv' htv'len).2
          dsimp [Ht] at h
          rw [htv'eq] at h
          exact h
        have hvlab' : cutLabel c ℓ v = ℓ (f j.1 (c' j.1 0)) - (r : ℤ) := by
          rw [hvlab, hroot_j]; rfl
        have hv'lab' : cutLabel c ℓ v' = ℓ (f j.1 (c' j.1 0)) - (r' : ℤ) := by
          rw [hv'lab, hroot_j]; rfl
        have hr_le : r ≤ ν j.1 := by
          have hHE' : (E : ℤ) ≤ (H : ℤ) := by exact_mod_cast hEH
          have : ((H : ℤ) - E) < (ν j.1 : ℤ) - r := by omega
          omega
        have hr'_le : r' ≤ ν j.1 := by
          have hHE' : (E : ℤ) ≤ (H : ℤ) := by exact_mod_cast hEH
          have : ((H : ℤ) - E) < (ν j.1 : ℤ) - r' := by omega
          omega
        let i'g : ℕ := ν j.1 - r
        let ig : ℕ := ν j.1 - r'
        have hi'g_cast : (i'g : ℤ) = (ν j.1 : ℤ) - r := Nat.cast_sub hr_le
        have hig_cast : (ig : ℤ) = (ν j.1 : ℤ) - r' := Nat.cast_sub hr'_le
        have hi'g_low : H - E ≤ i'g := by
          have hHEcast : ((H - E : ℕ) : ℤ) = (H : ℤ) - E := Nat.cast_sub hEH
          have : ((H - E : ℕ) : ℤ) < (i'g : ℤ) := by rw [hHEcast, hi'g_cast]; omega
          omega
        have hig_low : H - E ≤ ig := by
          have hHEcast : ((H - E : ℕ) : ℤ) = (H : ℤ) - E := Nat.cast_sub hEH
          have : ((H - E : ℕ) : ℤ) < (ig : ℤ) := by rw [hHEcast, hig_cast]; omega
          omega
        have hi'g_up : i'g ≤ 2 * B + 1 := by
          have : (i'g : ℤ) ≤ 2 * B + 1 := by rw [hi'g_cast]; omega
          exact_mod_cast this
        have hig_up : ig ≤ 2 * B + 1 := by
          have : (ig : ℤ) ≤ 2 * B + 1 := by rw [hig_cast]; omega
          exact_mod_cast this
        have hgdist := hgate j.1 i'g ig hi'g_low hi'g_up hig_low hig_up
        have hsubr : ν j.1 - i'g = r := by omega
        have hsubr' : ν j.1 - ig = r' := by omega
        rwa [hsubr, hsubr'] at hgdist
    have hcard_sub : Fintype.card {j : ι // j ≠ g0} = Fintype.card ι - 1 := by
      have h := Fintype.card_subtype_compl (fun j : ι => j = g0)
      have h1 : Fintype.card {j : ι // j = g0} = 1 := Fintype.card_subtype_eq g0
      rw [h1] at h
      exact h
    rw [SimpleGraph.Walk.length_reverse] at hcard
    have hle_i : i' + i + 2 ≤ 2 * B + 2 := by omega
    have hle2 : Fintype.card {j : ι // j ≠ g0} * m ≤ 2 * B + 2 :=
      le_trans hcard (le_trans hω_le hle_i)
    rw [hcard_sub] at hle2
    omega

  obtain ⟨t, htlen, htlow⟩ := hex_low
  have hPex : ∃ k, k ≤ ω.length ∧ Ht k ≤ (H : ℤ) := ⟨t, htlen, htlow⟩
  rcases exists_last_le hPex with ⟨T, hTrest⟩
  have hTle : T ≤ ω.length := hTrest.1
  have hTlow : Ht T ≤ (H : ℤ) := hTrest.2.1
  have hTmax : ∀ k, T < k → k ≤ ω.length → ¬ Ht k ≤ (H : ℤ) := hTrest.2.2
  have hTgt : ∀ n, T < n → n ≤ ω.length → (H : ℤ) < Ht n := by
    intro n hTn hnlen
    have hnot := hTmax n hTn hnlen
    omega
  have hwend : ω.getVert ω.length = cutRight c N (μ - i) := ω.getVert_length
  have hTlt : T < ω.length := by
    by_contra hnot
    have hge : ω.length ≤ T := Nat.le_of_not_gt hnot
    have hTeq : T = ω.length := le_antisymm hTle hge
    have hHend : Ht ω.length = (i : ℤ) := by
      dsimp [Ht]
      rw [hwend, hRheight]
    rw [hTeq] at hTlow
    have hHi : (H : ℤ) < (i : ℤ) := by
      have h1 : (Q : ℤ) ≤ i := by exact_mod_cast hQi
      have h2 : (H : ℤ) < Q := by exact_mod_cast hHQ
      omega
    omega
  have hroot_label_high : lam0 + (2 * B + 2 : ℤ) ≤ ℓ (f₀ (c₀ 0)) := by
    rw [hroot_eq]
    have hrH := hroot_height
    omega
  have hQ0e_le_Q : Q₀ + e ≤ Q := le_trans (Nat.add_le_add_left heE Q₀) hQ
  have hQ0e_le_i : Q₀ + e ≤ i := le_trans hQ0e_le_Q hQi
  have hQ0e_le_B2 : Q₀ + e ≤ 2 * B + 1 := by omega
  have hright_Q : blockMap c N ℓ M₀ a₀ f₀ (cutRight c₀ M₀ (μ₀ - Q₀)) =
      cutRight c N (μ - (Q₀ + e)) := by
    have h := hright_map (Q₀ + e) (by omega) hQ0e_le_B2
    have hsub : Q₀ + e - e = Q₀ := by omega
    rwa [hsub] at h
  have hhigh_after : ∀ p, a₀ + M₀ ≤ p → p ≤ N →
      ℓ (c 0) - (μ : ℤ) + (2 * B + 2) ≤ ℓ (c p) := by
    intro p hp1 hp2
    exact hhigh p hp2 (by rintro ⟨_, h2⟩; omega) (by intro g; have := hpos g; omega)
  have hRinr : cutRight c N (μ - i) = (.inr (μ - i - 1) : V ⊕ ℕ) := by
    have hpos : 0 < μ - i := by omega
    have hsucc : μ - i = (μ - i - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact cutRight_add_one c N (μ - i - 1)
  have hRpre_good : goodPre c₀ f₀ μ μ₀ e (cutRight c N (μ - i)) =
      cutRight c₀ M₀ (μ₀ - (i - e)) := by
    rw [hRinr]
    have hpre_eq : e + μ₀ + (μ - i - 1) - μ = e + μ₀ - i - 1 := by omega
    have hpar : μ₀ - (i - e) = (e + μ₀ - i - 1) + 1 := by omega
    have hgood : goodPre c₀ f₀ μ μ₀ e (.inr (μ - i - 1) : V ⊕ ℕ) =
        (.inr (e + μ₀ + (μ - i - 1) - μ) : W₀ ⊕ ℕ) := rfl
    rw [hgood, hpre_eq, hpar, cutRight_add_one]
  have good_of_not_gate : ∀ k, k ≤ ω.length →
      (¬ ∃ g w, w ≠ c' g 0 ∧ ω.getVert k = .inl (f g w)) →
      IsGoodVertex c₀ f₀ B μ (ω.getVert k) := by
    intro k hkle hnotgate
    have hb := hgeod k hkle
    by_cases hinr : ∃ s, ω.getVert k = .inr s
    · obtain ⟨s, hs⟩ := hinr
      have hlab : cutLabel c ℓ (ω.getVert k) = ℓ (c 0) - (s + 1) := by
        rw [hs, cutLabel_inr]
        omega
      have hHt : Ht k = (μ : ℤ) - s - 1 := by
        dsimp [Ht]
        rw [hlab]
        omega
      refine Or.inr ⟨s, hs, ?_, ?_⟩
      · have h := hb.1
        omega
      · have h := hb.2
        omega
    · cases hx : ω.getVert k with
      | inr s => exact False.elim (hinr ⟨s, hx⟩)
      | inl v =>
          by_cases hmain : ∃ w, w ≠ c₀ 0 ∧ ω.getVert k = .inl (f₀ w)
          · rcases hmain with ⟨w, hw, hxk⟩
            exact Or.inl ⟨w, hw, by simpa [hx] using hxk⟩
          · exfalso
            obtain ⟨p, hpN, hpv⟩ := h.exists_eq v
            have hpvert : ω.getVert k = .inl (c p) := by rw [hx, hpv]
            have hp_out_main : ¬ (a₀ < p ∧ p < a₀ + M₀) := by
              rintro ⟨hp1, hp2⟩
              let w := c₀ (p - a₀)
              have hwM : p - a₀ ≤ M₀ := by omega
              have hp_eq : a₀ + (p - a₀) = p := by omega
              have hcpw : c p = f₀ w := by
                dsimp [w]
                have h := hf₀.apply_add (p - a₀) hwM
                rwa [hp_eq] at h
              have hxw : ω.getVert k = .inl (f₀ w) := by
                rw [hpvert, hcpw]
              by_cases hw0 : w = c₀ 0
              · have hcutlab : cutLabel c ℓ (ω.getVert k) = ℓ (f₀ (c₀ 0)) := by
                  rw [hxw, hw0, cutLabel_inl]
                have hrootH := hroot_label_high
                have hup := hb.2
                dsimp [Ht] at hup
                omega
              · exact hmain ⟨w, hw0, hxw⟩
            have hp_out_gate : ∀ g, ¬ (a g < p ∧ p < a g + M g) := by
              intro g ⟨hp1, hp2⟩
              let w := c' g (p - a g)
              have hwM : p - a g ≤ M g := by omega
              have hp_eq : a g + (p - a g) = p := by omega
              have hcpw : c p = f g w := by
                dsimp [w]
                have h := (hf g).apply_add (p - a g) hwM
                rwa [hp_eq] at h
              have hxw : ω.getVert k = .inl (f g w) := by
                rw [hpvert, hcpw]
              by_cases hw0 : w = c' g 0
              · have hcutlab : cutLabel c ℓ (ω.getVert k) = ℓ (f g (c' g 0)) := by
                  rw [hxw, hw0, cutLabel_inl]
                have hrootH := hroot_g_high g
                have hup := hb.2
                dsimp [Ht] at hup
                omega
              · exact hnotgate ⟨g, w, hw0, hxw⟩
            have hh := hhigh p hpN hp_out_main hp_out_gate
            have hcutlab : cutLabel c ℓ (ω.getVert k) = ℓ (c p) := by
              rw [hpvert, cutLabel_inl]
            have hup := hb.2
            dsimp [Ht] at hup
            omega
  have hco_nat :
      (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i')) (cutRight c N (μ - (Q₀ + e))) +
          (i - (Q₀ + e)) ≤
        (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i')) (cutRight c N (μ - i)) + δ := by
    by_cases hga : ∃ s, T ≤ s ∧ s ≤ ω.length ∧
        ∃ g w, w ≠ c' g 0 ∧ ω.getVert s = .inl (f g w)
    · obtain ⟨s0, hTs0, hs0le, hs0gate⟩ := hga
      rcases exists_last_le
        (P := fun k => ∃ g w, w ≠ c' g 0 ∧ ω.getVert k = .inl (f g w))
        (⟨s0, hs0le, hs0gate⟩) with ⟨s, hsrest⟩
      have hsle : s ≤ ω.length := hsrest.1
      have hsgate : ∃ g w, w ≠ c' g 0 ∧ ω.getVert s = .inl (f g w) := hsrest.2.1
      have hsmax : ∀ k, s < k → k ≤ ω.length →
          ¬ ∃ g w, w ≠ c' g 0 ∧ ω.getVert k = .inl (f g w) := hsrest.2.2
      have hs_ge_s0 : s0 ≤ s := by
        by_contra hlt
        have hlt' : s < s0 := Nat.lt_of_not_ge hlt
        exact hsmax s0 hlt' hs0le hs0gate
      have hTs : T ≤ s := le_trans hTs0 hs_ge_s0
      have hRnotgate : ¬ ∃ g w, w ≠ c' g 0 ∧ ω.getVert ω.length = .inl (f g w) := by
        rintro ⟨g, w, _, hw⟩
        rw [hwend, hRinr] at hw
        cases hw
      have hs_lt : s < ω.length := by
        by_contra hnot
        have hse : s = ω.length := le_antisymm hsle (Nat.le_of_not_gt hnot)
        have hg_s : ∃ g w, w ≠ c' g 0 ∧ ω.getVert ω.length = .inl (f g w) := by
          rwa [hse] at hsgate
        exact hRnotgate hg_s
      let z := ω.getVert (s + 1)
      have hs1_le : s + 1 ≤ ω.length := by omega
      have hz_height : (H : ℤ) < Ht (s + 1) := hTgt (s + 1) (by omega) hs1_le
      have hz_notgate : ¬ ∃ g w, w ≠ c' g 0 ∧ z = .inl (f g w) := by
        intro h; exact hsmax (s + 1) (by omega) hs1_le h
      have hz_good : IsGoodVertex c₀ f₀ B μ z :=
        good_of_not_gate (s + 1) hs1_le hz_notgate
      have hgood_after : ∀ k, s < k → k ≤ ω.length →
          IsGoodVertex c₀ f₀ B μ (ω.getVert k) := by
        intro k hsk hkle
        exact good_of_not_gate k hkle (hsmax k hsk hkle)
      obtain ⟨g, wg, hwg, hxg⟩ := hsgate
      have hadj_s : (cutGraph c N ℓ).Adj (ω.getVert s) z := ω.adj_getVert_succ (i := s) hs_lt
      have he_le_H : (e : ℤ) ≤ (H : ℤ) := by
        have h : (e : ℤ) ≤ E := by exact_mod_cast heE
        have h2 : (E : ℤ) ≤ H := by exact_mod_cast hEH
        omega
      have hz_le_B : cutLabel c ℓ z - (ℓ (c 0) - (μ : ℤ)) ≤ 2 * B + 1 := by
        have h := (hgeod (s + 1) hs1_le).2
        dsimp [Ht, z] at h
        exact h
      have hu_nonneg : 0 ≤ Ht (s + 1) - (e : ℤ) := by omega
      let u : ℕ := (Ht (s + 1) - (e : ℤ)).toNat
      have huval : (u : ℤ) = Ht (s + 1) - (e : ℤ) := by
        dsimp [u]
        exact Int.toNat_of_nonneg hu_nonneg
      have hu_cast : (u : ℤ) + (e : ℤ) = cutLabel c ℓ z - (ℓ (c 0) - (μ : ℤ)) := by
        rw [huval]
        dsimp [Ht, z]
        omega
      obtain ⟨w0, hw0ne, hz_inl, hgood_cut⟩ := gate_edge_to_main_left h hf₀ h₀ hμ₀
        hf hdisj hpos hhigh hroot_label_high hwg hxg hz_good hz_notgate he hroot_height
        hu_cast hz_le_B hadj_s
      have hblock_good : blockMap c N ℓ M₀ a₀ f₀ (goodPre c₀ f₀ μ μ₀ e z) = z :=
        goodPre_blockMap h hf₀ h₀ he hroot_height hhigh_after hz_good
      have hblock_cut : blockMap c N ℓ M₀ a₀ f₀
          (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - u)) = z := by
        rw [← hgood_cut]
        exact hblock_good
      obtain ⟨Pseg, hPseg⟩ := mapped_good_segment h hf₀ h₀ he hroot_height hhigh_after
        ω (s := s + 1) (e' := ω.length) hs1_le le_rfl
        (fun k hn1 hn2 => hgood_after k (by omega) hn2)
      have hend_eq : goodPre c₀ f₀ μ μ₀ e (ω.getVert ω.length) =
          cutRight c₀ M₀ (μ₀ - (i - e)) := by
        rw [hwend, hRpre_good]
      let Pseg' := Pseg.copy rfl hend_eq
      have hdist_suf : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist
          (goodPre c₀ f₀ μ μ₀ e z) (cutRight c₀ M₀ (μ₀ - (i - e))) ≤
            ω.length - (s + 1) := by
        have h := SimpleGraph.dist_le Pseg'
        rw [SimpleGraph.Walk.length_copy, hPseg] at h
        exact h
      have htargetQ0 : Q₀ ≤ i - e := by omega
      have htargetP : i - e ≤ P := by
        have hBP : B + C₂ ≤ P := hP
        omega
      have hupper_imposs : ¬ ((C₁ : ℤ) ≤ (u : ℤ)) := by
        intro huC
        have hconf_lower : ((i - e : ℕ) : ℤ) + (C₂ : ℤ) ≤
            (u : ℤ) + (((cutGraph c₀ M₀ (ℓ ∘ f₀)).dist
              (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - u))
              (cutRight c₀ M₀ (μ₀ - (i - e))) : ℕ) : ℤ) := by
          by_cases huP : (u : ℤ) ≤ (P : ℤ)
          · have huC1 : C₁ ≤ u := by exact_mod_cast huC
            have huP' : u ≤ P := by exact_mod_cast huP
            have hdistconf := hconf.add_le_dist u (i - e) huC1 huP' htargetQ0 htargetP
            have hdistconf' : ((i - e : ℕ) : ℤ) + (C₂ : ℤ) ≤
                (u : ℤ) + (((cutGraph c₀ M₀ (ℓ ∘ f₀)).dist
                  (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - u))
                  (cutRight c₀ M₀ (μ₀ - (i - e))) : ℕ) : ℤ) := by
              exact_mod_cast hdistconf
            exact hdistconf'
          · have huPgt : (P : ℤ) < u := lt_of_not_ge huP
            have hdist_nonneg : (0 : ℤ) ≤
                (((cutGraph c₀ M₀ (ℓ ∘ f₀)).dist
                  (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - u))
                  (cutRight c₀ M₀ (μ₀ - (i - e))) : ℕ) : ℤ) := by
              exact_mod_cast Nat.zero_le _
            have hieB' : ((i - e : ℕ) : ℤ) ≤ B := by
              have : i - e ≤ B := by omega
              exact_mod_cast this
            have hBP' : (B : ℤ) + (C₂ : ℤ) ≤ P := by exact_mod_cast hP
            omega
        let wpre := (ω.drop T).take (s + 1 - T)
        have hwpre_len : wpre.length = s + 1 - T := by
          dsimp [wpre]
          rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
          have hle' : s + 1 - T ≤ ω.length - T := by omega
          rw [min_eq_left hle']
        have hstart : (ω.drop T).getVert 0 = ω.getVert T := by
          rw [SimpleGraph.Walk.drop_getVert]
          congr 1
        have hend : (ω.drop T).getVert (s + 1 - T) = ω.getVert (s + 1) := by
          rw [SimpleGraph.Walk.drop_getVert]
          congr 1
          omega
        have hdist_pre : (cutGraph c N ℓ).dist (ω.getVert T) z ≤ s + 1 - T := by
          have h := SimpleGraph.dist_le wpre
          have h' : (cutGraph c N ℓ).dist (ω.getVert T) (ω.getVert (s + 1)) ≤ wpre.length := by
            simpa [hstart, hend] using h
          simpa [hwpre_len, z] using h'
        have hlip_pre : |cutLabel c ℓ (ω.getVert T) - cutLabel c ℓ z| ≤
            ((s + 1 - T : ℕ) : ℤ) := by
          have hh := h.abs_cutLabel_sub_le_dist (ω.getVert T) z
          have hdist_cast : (((cutGraph c N ℓ).dist (ω.getVert T) z : ℕ) : ℤ) ≤
              ((s + 1 - T : ℕ) : ℤ) := by exact_mod_cast hdist_pre
          exact le_trans hh hdist_cast
        have hdiff_le : (e : ℤ) + (u : ℤ) - (H : ℤ) ≤ ((s + 1 - T : ℕ) : ℤ) := by
          have hneg := neg_le_abs (cutLabel c ℓ (ω.getVert T) - cutLabel c ℓ z)
          have hle := le_trans hneg hlip_pre
          have hlab_y : cutLabel c ℓ (ω.getVert T) = lam0 + Ht T := by
            dsimp [Ht]; omega
          have hlab_z : cutLabel c ℓ z = lam0 + (e : ℤ) + (u : ℤ) := by
            dsimp [lam0]
            omega
          rw [hlab_z, hlab_y] at hle
          dsimp [lam0] at hle
          omega
        have hsuf_ge : (((cutGraph c₀ M₀ (ℓ ∘ f₀)).dist
            (cutLeft c₀ M₀ (ℓ ∘ f₀) (μ₀ - u))
            (cutRight c₀ M₀ (μ₀ - (i - e))) : ℕ) : ℤ) ≤
              ((ω.length - (s + 1) : ℕ) : ℤ) := by
          have hd := hdist_suf
          rw [hgood_cut] at hd
          exact_mod_cast hd
        have hsplit : ((ω.length - T : ℕ) : ℤ) =
            ((s + 1 - T : ℕ) : ℤ) + ((ω.length - (s + 1) : ℕ) : ℤ) := by
          have hnat : ω.length - T = (s + 1 - T) + (ω.length - (s + 1)) := by omega
          exact_mod_cast hnat
        have hdrop_len : ((ω.length - T : ℕ) : ℤ) = (ω.length : ℤ) - T := Nat.cast_sub hTle
        have hlower : (i : ℤ) + (C₂ : ℤ) - (H : ℤ) ≤ (ω.length : ℤ) - T := by
          rw [← hdrop_len, hsplit]
          omega
        have hdist_y_end : (((cutGraph c N ℓ).dist (ω.getVert T)
            (cutRight c N (μ - i)) : ℕ) : ℤ) ≤ (H : ℤ) + i + 2 := by
          have hd := dist_upper_of_heights h hμ (hgeod T hTle).1 hRge
          have hlab_y : cutLabel c ℓ (ω.getVert T) - (ℓ (c 0) - (μ : ℤ)) = Ht T := by
            dsimp [Ht]
          rw [hlab_y, hRheight] at hd
          omega
        have hdrop_eq : ω.length - T =
            (cutGraph c N ℓ).dist (ω.getVert T) (cutRight c N (μ - i)) := by
          have hdrop := SimpleGraph.length_eq_dist_of_subwalk hω
            (SimpleGraph.Walk.isSubwalk_drop ω T)
          rw [SimpleGraph.Walk.drop_length] at hdrop
          exact hdrop
        have hdrop_le : ((ω.length : ℤ) - T) ≤ (H : ℤ) + i + 2 := by
          have hd := hdist_y_end
          rw [← hdrop_eq, hdrop_len] at hd
          exact hd
        have hC' : (2 : ℤ) * H + 2 < C₂ := by exact_mod_cast hC
        omega
      have hult : (u : ℤ) < (C₁ : ℤ) := lt_of_not_ge hupper_imposs
      have hy_low : cutLabel c₀ (ℓ ∘ f₀) (goodPre c₀ f₀ μ μ₀ e z) ≤
          (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) + (C₁ : ℤ) := by
        rw [hgood_cut, h₀.cutLabel_cutLeft]
        have hroot : (ℓ ∘ f₀) (c₀ 0) = ℓ (c 0) - (μ : ℤ) + (e : ℤ) + (μ₀ : ℤ) := by
          have h : (ℓ ∘ f₀) (c₀ 0) = ℓ (c 0) - (μ : ℤ) + (e : ℤ) + (μ₀ : ℤ) := by
            have hh := he; omega
          simpa [Function.comp_apply] using h
        have hu_le : (u : ℤ) ≤ (μ₀ : ℤ) := by
          have hup := hz_le_B
          have hrH := hroot_height
          have := hu_cast
          omega
        have hu_le_nat : u ≤ μ₀ := by exact_mod_cast hu_le
        rw [Nat.cast_sub hu_le_nat, hroot]
        omega
      have hpref_dist : (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i')) z ≤ s + 1 := by
        have htake := SimpleGraph.dist_le (ω.take (s + 1))
        have hlen : (ω.take (s + 1)).length = s + 1 := by
          rw [SimpleGraph.Walk.take_length]
          exact min_eq_left hs1_le
        simpa [hlen, z] using htake
      have hpre : (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
          (blockMap c N ℓ M₀ a₀ f₀ (goodPre c₀ f₀ μ μ₀ e z)) ≤ s + 1 := by
        rw [hblock_good]
        exact hpref_dist
      have hsuf' : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist
          (goodPre c₀ f₀ μ μ₀ e z) (cutRight c₀ M₀ (μ₀ - (i - e))) ≤
            ω.length - (s + 1) := hdist_suf
      have hco := right_end_argument h hf₀ h₀ hconf hright_Q htargetQ0 htargetP hQ0e_le_i
        hy_low hpre hsuf'
      have hsum : (s + 1) + (ω.length - (s + 1)) = ω.length := by omega
      rw [hsum, hω] at hco
      exact hco
    · have hall_good : ∀ k, T ≤ k → k ≤ ω.length →
          IsGoodVertex c₀ f₀ B μ (ω.getVert k) := by
        intro k hTk hkle
        apply good_of_not_gate k hkle
        intro hg
        exact hga ⟨k, hTk, hkle, hg⟩
      obtain ⟨Pseg, hPseg⟩ := mapped_good_segment h hf₀ h₀ he hroot_height hhigh_after
        ω (s := T) (e' := ω.length) hTle le_rfl hall_good
      have hend_eq : goodPre c₀ f₀ μ μ₀ e (ω.getVert ω.length) =
          cutRight c₀ M₀ (μ₀ - (i - e)) := by
        rw [hwend, hRpre_good]
      let Pseg' := Pseg.copy rfl hend_eq
      have hdist_suf : (cutGraph c₀ M₀ (ℓ ∘ f₀)).dist
          (goodPre c₀ f₀ μ μ₀ e (ω.getVert T))
          (cutRight c₀ M₀ (μ₀ - (i - e))) ≤ ω.length - T := by
        have h := SimpleGraph.dist_le Pseg'
        rw [SimpleGraph.Walk.length_copy, hPseg] at h
        exact h
      have htargetQ0 : Q₀ ≤ i - e := by omega
      have htargetP : i - e ≤ P := by
        have hBP : B + C₂ ≤ P := hP
        omega
      have hblock_T : blockMap c N ℓ M₀ a₀ f₀
          (goodPre c₀ f₀ μ μ₀ e (ω.getVert T)) = ω.getVert T :=
        goodPre_blockMap h hf₀ h₀ he hroot_height hhigh_after (hall_good T le_rfl hTle)
      have hy_low : cutLabel c₀ (ℓ ∘ f₀) (goodPre c₀ f₀ μ μ₀ e (ω.getVert T)) ≤
          (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) + (C₁ : ℤ) := by
        have hlab_map : cutLabel c₀ (ℓ ∘ f₀)
            (goodPre c₀ f₀ μ μ₀ e (ω.getVert T)) = cutLabel c ℓ (ω.getVert T) := by
          rw [← IsContourBlock.cutLabel_blockMap h hf₀ h₀
            (goodPre c₀ f₀ μ μ₀ e (ω.getVert T)), hblock_T]
        rw [hlab_map]
        have hlab_y : cutLabel c ℓ (ω.getVert T) = lam0 + Ht T := by
          dsimp [Ht]; omega
        have hhe : (ℓ ∘ f₀) (c₀ 0) - (μ₀ : ℤ) = lam0 + (e : ℤ) := by
          simpa [lam0] using he
        have hHtT : Ht T ≤ (C₁ : ℤ) := by
          have hH := hTlow
          have hHC' : (H : ℤ) ≤ C₁ := by exact_mod_cast hHC
          omega
        have he_nonneg : (0 : ℤ) ≤ (e : ℤ) := by exact_mod_cast Nat.zero_le e
        rw [hlab_y]
        omega
      have hpref_dist : (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
          (ω.getVert T) ≤ T := by
        have htake := SimpleGraph.dist_le (ω.take T)
        have hlen : (ω.take T).length = T := by
          rw [SimpleGraph.Walk.take_length]
          exact min_eq_left hTle
        simpa [hlen] using htake
      have hpre : (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
          (blockMap c N ℓ M₀ a₀ f₀ (goodPre c₀ f₀ μ μ₀ e (ω.getVert T))) ≤ T := by
        rw [hblock_T]
        exact hpref_dist
      have hco := right_end_argument h hf₀ h₀ hconf hright_Q htargetQ0 htargetP hQ0e_le_i
        hy_low hpre hdist_suf
      have hsum : T + (ω.length - T) = ω.length := by omega
      rw [hsum, hω] at hco
      exact hco
  have hRQdist : (cutGraph c N ℓ).dist (cutRight c N (μ - (Q₀ + e)))
      (cutRight c N (μ - Q)) = Q - (Q₀ + e) := by
    have h := h.dist_cutRight (μ - (Q₀ + e)) (μ - Q)
    have hcast1 : ((μ - (Q₀ + e) : ℕ) : ℤ) = (μ : ℤ) - (Q₀ + e) :=
      Nat.cast_sub (by omega)
    have hcast2 : ((μ - Q : ℕ) : ℤ) = (μ : ℤ) - Q := Nat.cast_sub (by omega)
    rw [hcast1, hcast2] at h
    have hdiff : (μ : ℤ) - (Q₀ + e) - ((μ : ℤ) - Q) = (Q : ℤ) - (Q₀ + e) := by omega
    rw [hdiff] at h
    have hd_int : (((cutGraph c N ℓ).dist (cutRight c N (μ - (Q₀ + e)))
        (cutRight c N (μ - Q)) : ℕ) : ℤ) = ((Q - (Q₀ + e) : ℕ) : ℤ) := by
      rw [h, Nat.cast_sub hQ0e_le_Q]
      exact abs_of_nonneg (by exact_mod_cast Nat.zero_le _)
    exact_mod_cast hd_int
  have htri_final : (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
      (cutRight c N (μ - Q)) ≤
        (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
          (cutRight c N (μ - (Q₀ + e))) + (Q - (Q₀ + e)) := by
    have htri : (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
        (cutRight c N (μ - Q)) ≤
          (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
            (cutRight c N (μ - (Q₀ + e))) +
            (cutGraph c N ℓ).dist (cutRight c N (μ - (Q₀ + e)))
              (cutRight c N (μ - Q)) :=
      h.connected_cutGraph.dist_triangle
    omega
  have hsumsub : i - Q + (Q - (Q₀ + e)) = i - (Q₀ + e) := by omega
  calc
    (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i')) (cutRight c N (μ - Q)) + (i - Q)
        ≤ ((cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
            (cutRight c N (μ - (Q₀ + e))) + (Q - (Q₀ + e))) + (i - Q) := by omega
    _ = (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i'))
          (cutRight c N (μ - (Q₀ + e))) + (i - (Q₀ + e)) := by omega
    _ ≤ (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i')) (cutRight c N (μ - i)) + δ := hco_nat

end BrownianMap

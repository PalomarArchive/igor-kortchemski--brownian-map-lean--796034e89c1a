/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.ContourSegment
public import BrownianMap.Quadrangulations.CutGraphDistance
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Retraction of the graph of the corners onto the cut graph of a part of the contour

The part of a labelled contour between two visits `a` and `a + M` of the same vertex is a labelled
contour. The map `segmentRetract` sends the vertices of the whole contour to the cut graph of
this part: a vertex visited in the part is fixed, a vertex visited before the part goes to the
left boundary at the same level, and any other vertex to the right boundary at the same level.

Between vertices of the contour that are not visited both before and after the part (other than
`c a`), the retraction sends each edge of the graph drawn from the corners to an edge or to a point.
Hence a walk through such vertices is at least as long as the distance of the images of its ends.
-/

@[expose] public section

namespace BrownianMap

variable {V : Type*} {c : ℕ → V} {N a M : ℕ} {ℓ : V → ℤ}
  {G : SimpleGraph (Option V)}

open scoped Classical in
/-- The retraction of the vertices of a labelled contour onto the cut graph of its part between
two visits `a` and `a + M` of the same vertex. A vertex visited in this part is fixed. A vertex
visited before the part goes to the vertex with the same label of the left boundary, and another
vertex to the vertex with the same label of the right boundary; the labels greater than that of
`c a` are replaced by it. -/
noncomputable def segmentRetract (c : ℕ → V) (ℓ : V → ℤ) (a M : ℕ) (v : V) :
    {v : V // ∃ q ≤ M, c (a + q) = v} ⊕ ℕ :=
  if h : ∃ q ≤ M, c (a + q) = v then .inl ⟨v, h⟩
  else if ∃ p < a, c p = v then
    cutLeft (contourSegment c a M) M (ℓ ∘ Subtype.val) (ℓ (c a) - ℓ v).toNat
  else cutRight (contourSegment c a M) M (ℓ (c a) - ℓ v).toNat

private lemma cutLeft_zero (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) :
    cutLeft c N ℓ 0 = .inl (c 0) := by
  have h0 : (0 : ℕ) ∈ {p : ℕ | cutLabelAt c N ℓ p = ℓ (c 0) - ((0 : ℕ) : ℤ)} := by
    simp [cutLabelAt_of_le c N ℓ (Nat.zero_le N)]
  have hle : sInf {p : ℕ | cutLabelAt c N ℓ p = ℓ (c 0) - ((0 : ℕ) : ℤ)} ≤ 0 :=
    Nat.sInf_le h0
  have heq : sInf {p : ℕ | cutLabelAt c N ℓ p = ℓ (c 0) - ((0 : ℕ) : ℤ)} = 0 := by
    omega
  rw [cutLeft, heq]
  exact cutVertex_of_le c N (Nat.zero_le N)

private lemma contourSegment_zero (c : ℕ → V) (a M : ℕ) :
    (contourSegment c a M 0 : V) = c a := by
  simp [contourSegment]

/-- The retraction fixes the vertices visited in the part. -/
theorem segmentRetract_inside (c : ℕ → V) (ℓ : V → ℤ) (a M p : ℕ) (hp : p ≤ M) :
    segmentRetract c ℓ a M (c (a + p)) = .inl (contourSegment c a M p) := by
  have hmem : ∃ q ≤ M, c (a + q) = c (a + p) := ⟨p, hp, rfl⟩
  have hif : segmentRetract c ℓ a M (c (a + p)) = .inl ⟨c (a + p), hmem⟩ := by
    unfold segmentRetract
    simp only [hmem, ↓reduceDIte]
  rw [hif]
  congr 1
  exact Subtype.ext (coe_contourSegment c a hp).symm

/-- A vertex visited before the part, but not after it, goes to the left boundary at the level of
its label. -/
theorem segmentRetract_left (h : IsLabelledContour c N ℓ) (hN : a + M ≤ N)
    (ha : c a = c (a + M)) {x : V}
    (hx : ∀ p q, p ≤ a → a + M ≤ q → q ≤ N → c p = x → c q = x → x = c a)
    {p : ℕ} (hp : p ≤ a) (hxp : c p = x) :
    segmentRetract c ℓ a M x =
      cutLeft (contourSegment c a M) M (ℓ ∘ Subtype.val) (ℓ (c a) - ℓ x).toNat := by
  by_cases hxz : x = c a
  · subst hxz
    have hmem : ∃ q ≤ M, c (a + q) = c a := ⟨0, Nat.zero_le M, by simp⟩
    have hif : segmentRetract c ℓ a M (c a) = .inl ⟨c a, hmem⟩ := by
      unfold segmentRetract
      simp only [hmem, ↓reduceDIte]
    have hsub : (⟨c a, hmem⟩ : {v : V // ∃ q ≤ M, c (a + q) = v}) =
        contourSegment c a M 0 := by
      exact Subtype.ext (contourSegment_zero c a M).symm
    rw [hif, hsub, sub_self, Int.toNat_zero, cutLeft_zero]
  · have hpa : p < a := by
      rcases lt_or_eq_of_le hp with hlt | heq
      · exact hlt
      · exfalso; apply hxz; rw [← hxp, heq]
    have hnotseg : ¬ ∃ q ≤ M, c (a + q) = x := by
      rintro ⟨q, hq, hqx⟩
      let w : {v : V // ∃ q ≤ M, c (a + q) = v} := ⟨x, q, hq, hqx⟩
      have hw0 : w ≠ contourSegment c a M 0 := by
        intro hw
        have hv : (w : V) = (contourSegment c a M 0 : V) := by rw [hw]
        rw [contourSegment_zero] at hv
        have hv' : x = c a := by simpa [w] using hv
        exact hxz hv'
      have hb := h.isContourBlock_contourSegment hN ha
      have hpN : p ≤ N := by omega
      have hcpw : c p = (w : V) := hxp
      have hlt := hb.lt_of_apply_eq w p hw0 hpN hcpw
      omega
    have hbefore : ∃ p < a, c p = x := ⟨p, hpa, hxp⟩
    unfold segmentRetract
    simp only [hnotseg, ↓reduceDIte, hbefore, ↓reduceIte]

/-- A vertex visited after the part, but not before it, goes to the right boundary at the level of
its label. -/
theorem segmentRetract_right (h : IsLabelledContour c N ℓ) (hN : a + M ≤ N)
    (ha : c a = c (a + M)) {x : V}
    (hx : ∀ p q, p ≤ a → a + M ≤ q → q ≤ N → c p = x → c q = x → x = c a)
    {p : ℕ} (hp : a + M ≤ p) (hpN : p ≤ N) (hxp : c p = x) :
    segmentRetract c ℓ a M x =
      cutRight (contourSegment c a M) M (ℓ (c a) - ℓ x).toNat := by
  have h' := h.isLabelledContour_contourSegment hN ha
  by_cases hxz : x = c a
  · subst hxz
    have hmem : ∃ q ≤ M, c (a + q) = c a := ⟨0, Nat.zero_le M, by simp⟩
    have hif : segmentRetract c ℓ a M (c a) = .inl ⟨c a, hmem⟩ := by
      unfold segmentRetract
      simp only [hmem, ↓reduceDIte]
    have hsub : (⟨c a, hmem⟩ : {v : V // ∃ q ≤ M, c (a + q) = v}) =
        contourSegment c a M 0 := by
      exact Subtype.ext (contourSegment_zero c a M).symm
    rw [hif, hsub, sub_self, Int.toNat_zero, cutRight_zero]
    rw [h'.last]
  · have hnotseg : ¬ ∃ q ≤ M, c (a + q) = x := by
      rintro ⟨q, hq, hqx⟩
      let w : {v : V // ∃ q ≤ M, c (a + q) = v} := ⟨x, q, hq, hqx⟩
      have hw0 : w ≠ contourSegment c a M 0 := by
        intro hw
        have hv : (w : V) = (contourSegment c a M 0 : V) := by rw [hw]
        rw [contourSegment_zero] at hv
        have hv' : x = c a := by simpa [w] using hv
        exact hxz hv'
      have hb := h.isContourBlock_contourSegment hN ha
      have hcpw : c p = (w : V) := hxp
      have hlt := hb.lt_of_apply_eq w p hw0 hpN hcpw
      omega
    have hnotbefore : ¬ ∃ q < a, c q = x := by
      rintro ⟨q, hqa, hqx⟩
      exact hxz (hx q p (le_of_lt hqa) hp hpN hqx hxp)
    unfold segmentRetract
    simp only [hnotseg, ↓reduceDIte, hnotbefore, ↓reduceIte]

private lemma toNat_eq_or_succ (L u v : ℤ) (hv : v = u - 1) :
    (L - v).toNat = (L - u).toNat ∨ (L - v).toNat = (L - u).toNat + 1 := by
  omega

private lemma adj_cutLeft_succ' (h : IsLabelledContour c N ℓ) (r : ℕ) :
    (cutGraph c N ℓ).Adj (cutLeft c N ℓ r) (cutLeft c N ℓ (r + 1)) := by
  apply (SimpleGraph.dist_eq_one_iff_adj).mp
  have h4 := h.dist_cutLeft r (r + 1)
  have h1 : ((cutGraph c N ℓ).dist (cutLeft c N ℓ r) (cutLeft c N ℓ (r + 1)) : ℤ) = 1 := by
    rw [h4]
    have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
    rw [hcast]
    have hsub : (r : ℤ) - ((r : ℤ) + 1) = -1 := by omega
    rw [hsub, abs_neg, abs_one]
  exact_mod_cast h1

private lemma adj_cutRight_succ' (h : IsLabelledContour c N ℓ) (r : ℕ) :
    (cutGraph c N ℓ).Adj (cutRight c N r) (cutRight c N (r + 1)) := by
  apply (SimpleGraph.dist_eq_one_iff_adj).mp
  have h4 := h.dist_cutRight r (r + 1)
  have h1 : ((cutGraph c N ℓ).dist (cutRight c N r) (cutRight c N (r + 1)) : ℤ) = 1 := by
    rw [h4]
    have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
    rw [hcast]
    have hsub : (r : ℤ) - ((r : ℤ) + 1) = -1 := by omega
    rw [hsub, abs_neg, abs_one]
  exact_mod_cast h1

private lemma cyclicTarget_some (h : IsLabelledContour c N ℓ)
    (hmin : ∀ v, ℓ (c 0) ≤ ℓ v) {i : ℕ} {y : V} (hi : i < N)
    (ht : IsCyclicTarget c N ℓ i (some y)) :
    ∃ j, i < j ∧ j ≤ N ∧ c j = y ∧ ℓ y = ℓ (c i) - 1 ∧
      ∀ p, i ≤ p → p < j → ℓ (c i) ≤ ℓ (c p) := by
  rcases ht with ⟨m, hmIcc, hcm, hlab, hminc⟩
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmIcc
  have him : i + m ≤ N := by
    by_contra hgt
    have hgt' : N < i + m := by omega
    have hklt : N - i < m := by omega
    have hadd : i + (N - i) = N := Nat.add_sub_of_le hi.le
    have hmod : (i + (N - i)) % N = 0 := by rw [hadd, Nat.mod_self]
    have hmem := hminc (N - i) hklt
    rw [hmod] at hmem
    have hle0 := hmin (c i)
    have hley := hmin y
    omega
  refine ⟨i + m, by omega, him, ?_, hlab, ?_⟩
  · rcases eq_or_lt_of_le him with hEq | hlt
    · rw [hEq, h.last]
      have hmod : (i + m) % N = 0 := by rw [hEq, Nat.mod_self]
      rw [← hcm, hmod]
    · rw [← hcm, Nat.mod_eq_of_lt hlt]
  · intro p hip hpj
    have hpm : p - i < m := by omega
    have hpN : p < N := by omega
    have hpeq : p = i + (p - i) := by omega
    have hmod : (i + (p - i)) % N = p := by
      rw [← hpeq, Nat.mod_eq_of_lt hpN]
    have hmem := hminc (p - i) hpm
    rwa [hmod] at hmem

private lemma label_contourSegment (c : ℕ → V) (a M q : ℕ) (ℓ : V → ℤ) (hq : q ≤ M) :
    (ℓ ∘ Subtype.val) (contourSegment c a M q) = ℓ (c (a + q)) := by
  simp [coe_contourSegment c a hq]

private lemma cutLabelAt_contourSegment (c : ℕ → V) (a M q : ℕ) (ℓ : V → ℤ) (hq : q ≤ M) :
    cutLabelAt (contourSegment c a M) M (ℓ ∘ Subtype.val) q = ℓ (c (a + q)) := by
  rw [cutLabelAt_of_le _ M _ hq, label_contourSegment c a M q ℓ hq]

private lemma adj_segmentRetract_target (h : IsLabelledContour c N ℓ)
    (hmin : ∀ v, ℓ (c 0) ≤ ℓ v) (hN : a + M ≤ N) (ha : c a = c (a + M))
    {x y : V}
    (hx : ∀ p q, p ≤ a → a + M ≤ q → q ≤ N → c p = x → c q = x → x = c a)
    (hy : ∀ p q, p ≤ a → a + M ≤ q → q ≤ N → c p = y → c q = y → y = c a)
    {i : ℕ} (hi : i < N) (hxi : c i = x) (ht : IsCyclicTarget c N ℓ i (some y)) :
    segmentRetract c ℓ a M x = segmentRetract c ℓ a M y ∨
      (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).Adj
        (segmentRetract c ℓ a M x) (segmentRetract c ℓ a M y) := by
  let c' := contourSegment c a M
  let ℓ' : {v : V // ∃ q ≤ M, c (a + q) = v} → ℤ := ℓ ∘ Subtype.val
  have h' : IsLabelledContour c' M ℓ' := h.isLabelledContour_contourSegment hN ha
  have hz : (c' 0 : V) = c a := contourSegment_zero c a M
  obtain ⟨j, hij, hjN, hcj, hly, hlab⟩ := cyclicTarget_some h hmin hi ht
  have hxi' : ℓ y = ℓ x - 1 := by rw [hly, hxi]
  by_cases h1 : j ≤ a
  · -- Case 1
    have hia : i ≤ a := by omega
    have hvx : segmentRetract c ℓ a M x =
        cutLeft c' M ℓ' (ℓ (c a) - ℓ x).toNat :=
      segmentRetract_left h hN ha hx hia hxi
    have hvy : segmentRetract c ℓ a M y =
        cutLeft c' M ℓ' (ℓ (c a) - ℓ y).toNat :=
      segmentRetract_left h hN ha hy h1 hcj
    rcases toNat_eq_or_succ (ℓ (c a)) (ℓ x) (ℓ y) hxi' with heq | hsucc
    · left; rw [hvx, hvy, heq]
    · right; rw [hvx, hvy, hsucc]; exact adj_cutLeft_succ' h' _
  · by_cases h2 : a + M ≤ i
    · -- Case 2
      have hvx : segmentRetract c ℓ a M x =
          cutRight c' M (ℓ (c a) - ℓ x).toNat :=
        segmentRetract_right h hN ha hx h2 (by omega) hxi
      have hvy : segmentRetract c ℓ a M y =
          cutRight c' M (ℓ (c a) - ℓ y).toNat :=
        segmentRetract_right h hN ha hy (by omega) hjN hcj
      rcases toNat_eq_or_succ (ℓ (c a)) (ℓ x) (ℓ y) hxi' with heq | hsucc
      · left; rw [hvx, hvy, heq]
      · right; rw [hvx, hvy, hsucc]; exact adj_cutRight_succ' h' _
    · have haj : a < j := by omega
      have hiam : i < a + M := by omega
      by_cases h3 : i ≤ a
      · -- Case 3: i ≤ a < j
        let r := (ℓ (c a) - ℓ x).toNat
        have hxleft : segmentRetract c ℓ a M x = cutLeft c' M ℓ' r :=
          segmentRetract_left h hN ha hx h3 hxi
        have hxle : ℓ x ≤ ℓ (c a) := by
          have := hlab a h3 haj
          rwa [hxi] at this
        have hr : (r : ℤ) = ℓ (c a) - ℓ x := by
          have hnonneg : 0 ≤ ℓ (c a) - ℓ x := by omega
          exact Int.toNat_of_nonneg hnonneg
        by_cases h4 : j < a + M
        · -- Case 3a
          let q := j - a
          have haq : a + q = j := by omega
          have hqM : q < M := by omega
          have hqle : q ≤ M := hqM.le
          have hvy_inside : segmentRetract c ℓ a M y = .inl (c' q) := by
            have := segmentRetract_inside c ℓ a M q hqle
            rw [haq, hcj] at this
            exact this
          have hcut : cutLeft c' M ℓ' (r + 1) = .inl (c' q) := by
            let S := {p : ℕ | cutLabelAt c' M ℓ' p = ℓ' (c' 0) - ((r + 1 : ℕ) : ℤ)}
            have hqmem : q ∈ S := by
              show cutLabelAt c' M ℓ' q = ℓ' (c' 0) - ((r + 1 : ℕ) : ℤ)
              rw [cutLabelAt_contourSegment c a M q ℓ hqle]
              have hc'0 : ℓ' (c' 0) = ℓ (c a) := by
                change ℓ (c' 0 : V) = ℓ (c a); rw [hz]
              rw [hc'0, haq, hcj]
              push_cast
              omega
            have hnoearly : ∀ p < q, p ∉ S := by
              intro p hpq hpS
              have hpM : p < M := by omega
              have hval : cutLabelAt c' M ℓ' p =
                  ℓ' (c' 0) - ((r + 1 : ℕ) : ℤ) := hpS
              rw [cutLabelAt_contourSegment c a M p ℓ hpM.le] at hval
              have hc'0 : ℓ' (c' 0) = ℓ (c a) := by
                change ℓ (c' 0 : V) = ℓ (c a); rw [hz]
              rw [hc'0] at hval
              push_cast at hval
              have hpx : ℓ x ≤ ℓ (c (a + p)) := by
                have hmem := hlab (a + p) (by omega) (by omega)
                simpa [hxi] using hmem
              omega
            have hSne : S.Nonempty := ⟨q, hqmem⟩
            have hle : sInf S ≤ q := Nat.sInf_le hqmem
            have hge : q ≤ sInf S := by
              by_contra hlt
              have hlt' : sInf S < q := by omega
              have hmem := Nat.sInf_mem hSne
              exact hnoearly (sInf S) hlt' hmem
            have hsinf : sInf S = q := le_antisymm hle hge
            change cutVertex c' M (sInf S) = .inl (c' q)
            rw [hsinf]
            exact cutVertex_of_le c' M hqle
          right
          rw [hxleft, hvy_inside, ← hcut]
          exact adj_cutLeft_succ' h' r
        · -- Case 3b
          have h4' : a + M ≤ j := by omega
          have hjne : j ≠ a + M := by
            intro hEq
            have hyz : y = c a := by rw [← hcj, hEq, ha]
            have hlyz : ℓ y = ℓ (c a) := by rw [hyz]
            omega
          have h4'' : a + M < j := by omega
          have hvy_right : segmentRetract c ℓ a M y =
              cutRight c' M (ℓ (c a) - ℓ y).toNat :=
            segmentRetract_right h hN ha hy h4' hjN hcj
          have hly_toNat : (ℓ (c a) - ℓ y).toNat = r + 1 := by omega
          have hcut_eq : cutLeft c' M ℓ' (r + 1) = cutRight c' M (r + 1) := by
            apply h'.cutLeft_eq_cutRight
            intro v
            obtain ⟨q, hq, hqv⟩ := v.property
            have hvval : ℓ' v = ℓ (c (a + q)) := by
              change ℓ v = ℓ (c (a + q))
              rw [← hqv]
            rw [hvval]
            have hc'0 : ℓ' (c' 0) = ℓ (c a) := by
              change ℓ (c' 0 : V) = ℓ (c a); rw [hz]
            rw [hc'0]
            push_cast
            have hlabel : ℓ x ≤ ℓ (c (a + q)) := by
              have hmem := hlab (a + q) (by omega) (by omega)
              simpa [hxi] using hmem
            omega
          right
          rw [hxleft, hvy_right, hly_toNat, ← hcut_eq]
          exact adj_cutLeft_succ' h' r
      · -- a < i < a + M
        have hai : a < i := by omega
        by_cases h4 : j ≤ a + M
        · -- Case 4
          let i' := i - a
          let j' := j - a
          have hai' : a + i' = i := by omega
          have haj' : a + j' = j := by omega
          have hi'M : i' ≤ M := by omega
          have hj'M : j' ≤ M := by omega
          have hi'j' : i' < j' := by omega
          have hvx : segmentRetract c ℓ a M x = .inl (c' i') := by
            have := segmentRetract_inside c ℓ a M i' hi'M
            rw [hai', hxi] at this
            exact this
          have hvy : segmentRetract c ℓ a M y = .inl (c' j') := by
            have := segmentRetract_inside c ℓ a M j' hj'M
            rw [haj', hcj] at this
            exact this
          have harc : IsCutArc c' M ℓ' i' j' := by
            refine ⟨hi'j', ?_, ?_⟩
            · rw [cutLabelAt_contourSegment c a M j' ℓ hj'M,
                cutLabelAt_contourSegment c a M i' ℓ hi'M, haj', hcj, hai', hxi, hxi']
            · intro k hik hkj
              rw [cutLabelAt_contourSegment c a M k ℓ (by omega),
                cutLabelAt_contourSegment c a M i' ℓ hi'M, hai', hxi]
              have := hlab (a + k) (by omega) (by omega)
              simpa [hxi] using this
          right
          rw [hvx, hvy]
          exact ⟨i', j', harc, Or.inl
            ⟨cutVertex_of_le c' M hi'M, cutVertex_of_le c' M hj'M⟩⟩
        · -- Case 5
          have h5 : a + M < j := by omega
          let i' := i - a
          have hai' : a + i' = i := by omega
          have hi'M : i' < M := by omega
          have hvx : segmentRetract c ℓ a M x = .inl (c' i') := by
            have := segmentRetract_inside c ℓ a M i' hi'M.le
            rw [hai', hxi] at this
            exact this
          let r := (ℓ (c a) - ℓ y).toNat
          have hvy : segmentRetract c ℓ a M y = cutRight c' M r :=
            segmentRetract_right h hN ha hy h5.le hjN hcj
          have hxle : ℓ x ≤ ℓ (c a) := by
            have := hlab (a + M) (by omega) (by omega)
            rw [← ha] at this
            simpa [hxi] using this
          have hr : (r : ℤ) = ℓ (c a) - ℓ x + 1 := by
            have hnonneg : 0 ≤ ℓ (c a) - ℓ y := by omega
            have h1 : (r : ℤ) = ℓ (c a) - ℓ y := Int.toNat_of_nonneg hnonneg
            omega
          have hr1 : 1 ≤ r := by omega
          have harc : IsCutArc c' M ℓ' i' (M + r) := by
            refine ⟨by omega, ?_, ?_⟩
            · rw [h'.cutLabelAt_add r, cutLabelAt_contourSegment c a M i' ℓ hi'M.le,
                hai', hxi]
              have hc'0 : ℓ' (c' 0) = ℓ (c a) := by
                change ℓ (c' 0 : V) = ℓ (c a); rw [hz]
              rw [hc'0, hr]
              omega
            · intro k hik hkMr
              rcases lt_or_ge k M with hkM | hkM
              · rw [cutLabelAt_contourSegment c a M k ℓ hkM.le,
                  cutLabelAt_contourSegment c a M i' ℓ hi'M.le, hai', hxi]
                have := hlab (a + k) (by omega) (by omega)
                simpa [hxi] using this
              · rcases eq_or_lt_of_le hkM with hkM' | hkM'
                · -- k = M
                  rw [← hkM', cutLabelAt_contourSegment c a M M ℓ le_rfl,
                    cutLabelAt_contourSegment c a M i' ℓ hi'M.le, hai', hxi]
                  rw [← ha]
                  exact hxle
                · -- M < k
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hkM')
                  have hslt : s < r := by omega
                  rw [h'.cutLabelAt_add s,
                    cutLabelAt_contourSegment c a M i' ℓ hi'M.le, hai', hxi]
                  have hc'0 : ℓ' (c' 0) = ℓ (c a) := by
                    change ℓ (c' 0 : V) = ℓ (c a); rw [hz]
                  rw [hc'0]
                  omega
          right
          rw [hvx, hvy]
          exact ⟨i', M + r, harc, Or.inl
            ⟨cutVertex_of_le c' M hi'M.le, rfl⟩⟩

/-- **Retraction onto a part of a contour.** Let a labelled contour start at a vertex of least
label, and let `a` and `a + M` be two visits of the same vertex. Leave out the other vertices that
are visited both before and after the part of the contour between these two visits. Then the
retraction onto the cut graph of this part sends each edge of the graph drawn from the corners,
between two of the remaining vertices of the contour, to an edge or to a point. -/
theorem IsLabelledContour.adj_segmentRetract (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) (hmin : ∀ v, ℓ (c 0) ≤ ℓ v) (hN : a + M ≤ N)
    (ha : c a = c (a + M)) {x y : V}
    (hx : ∀ p q, p ≤ a → a + M ≤ q → q ≤ N → c p = x → c q = x → x = c a)
    (hy : ∀ p q, p ≤ a → a + M ≤ q → q ≤ N → c p = y → c q = y → y = c a)
    (hxy : G.Adj (some x) (some y)) :
    segmentRetract c ℓ a M x = segmentRetract c ℓ a M y ∨
      (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).Adj
        (segmentRetract c ℓ a M x) (segmentRetract c ℓ a M y) := by
  rcases (hG (some x) (some y)).1 hxy with ⟨i, hi, h1 | h2⟩
  · rcases h1 with ⟨hxi, ht⟩
    have hxic : c i = x := Option.some.inj hxi.symm
    exact adj_segmentRetract_target h hmin hN ha hx hy hi hxic ht
  · rcases h2 with ⟨hyi, ht⟩
    have hyic : c i = y := Option.some.inj hyi.symm
    rcases adj_segmentRetract_target h hmin hN ha hy hx hi hyic ht with heq | hadj
    · left; exact heq.symm
    · right; exact hadj.symm

/-- **Distances in a part of a contour.** A walk in the graph drawn from the corners, from `x`
to `y`, that does not visit the extra vertex nor a vertex, other than `c a`, visited both before
and after the part of the contour, is at least as long as the distance of the images of `x` and
`y` in the cut graph of this part. -/
theorem IsLabelledContour.dist_segmentRetract_le (h : IsLabelledContour c N ℓ)
    (hG : IsCyclicCornerGraph c N ℓ G) (hmin : ∀ v, ℓ (c 0) ≤ ℓ v) (hN : a + M ≤ N)
    (ha : c a = c (a + M)) {x y : V} (ω : G.Walk (some x) (some y))
    (hω : ∀ u ∈ ω.support, ∃ v, u = some v ∧ ∀ p q, p ≤ a → a + M ≤ q → q ≤ N →
      c p = v → c q = v → v = c a) :
    (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).dist
      (segmentRetract c ℓ a M x) (segmentRetract c ℓ a M y) ≤ ω.length := by
  have h' : IsLabelledContour (contourSegment c a M) M (ℓ ∘ Subtype.val) :=
    h.isLabelledContour_contourSegment hN ha
  have hconn : (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).Connected :=
    h'.connected_cutGraph
  have aux : ∀ {u v : Option V} (ω : G.Walk u v),
      (∀ w ∈ ω.support, ∃ z, w = some z ∧ ∀ p q, p ≤ a → a + M ≤ q → q ≤ N →
        c p = z → c q = z → z = c a) →
      ∀ (x y : V), u = some x → v = some y →
        (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).dist
          (segmentRetract c ℓ a M x) (segmentRetract c ℓ a M y) ≤ ω.length := by
    intro u v ω
    induction ω with
    | nil =>
      intro hω x y hux hvy
      have hxy : x = y := Option.some.inj (hux.symm.trans hvy)
      subst hxy
      simp
    | cons hadj p ih =>
      intro hω x y hux hvy
      rename_i u0 v0 w0
      subst hux
      subst hvy
      obtain ⟨z, hvz, hzprop⟩ := hω v0 (by simp)
      subst hvz
      have hxprop : ∀ p q, p ≤ a → a + M ≤ q → q ≤ N → c p = x → c q = x → x = c a := by
        obtain ⟨x', hx', hx'prop⟩ := hω (some x) (by simp)
        have hxval : x = x' := Option.some.inj hx'
        subst hxval
        exact hx'prop
      have hstep := IsLabelledContour.adj_segmentRetract h hG hmin hN ha hxprop hzprop hadj
      have hstep_dist : (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).dist
          (segmentRetract c ℓ a M x) (segmentRetract c ℓ a M z) ≤ 1 := by
        rcases hstep with heq | hadj''
        · rw [heq]; simp
        · exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj'').le
      have hω_p : ∀ w ∈ p.support, ∃ z, w = some z ∧ ∀ p₁ q, p₁ ≤ a → a + M ≤ q →
          q ≤ N → c p₁ = z → c q = z → z = c a := by
        intro w hw
        exact hω w (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hw)
      have htail := ih hω_p z y rfl rfl
      have htri : (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).dist
          (segmentRetract c ℓ a M x) (segmentRetract c ℓ a M y) ≤
          (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).dist
            (segmentRetract c ℓ a M x) (segmentRetract c ℓ a M z) +
          (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).dist
            (segmentRetract c ℓ a M z) (segmentRetract c ℓ a M y) :=
        hconn.dist_triangle
      rw [SimpleGraph.Walk.length_cons]
      omega
  exact aux ω hω x y rfl rfl

end BrownianMap

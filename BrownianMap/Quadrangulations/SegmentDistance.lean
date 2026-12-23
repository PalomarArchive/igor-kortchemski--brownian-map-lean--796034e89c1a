/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.ContourSegment
public import BrownianMap.Quadrangulations.SegmentRetract
public import BrownianMap.Quadrangulations.LateralCrossing
import all BrownianMap.Quadrangulations.SameContour
import all BrownianMap.Quadrangulations.BlockRemoval

/-!
# Comparison of the cut graph of a part of a contour with the whole graph

A part of a labelled contour is a labelled contour. We compare distances in the cut graph of this
part with distances in the graph drawn from all corners of the contour, and with distances in the
cut graph of the whole contour. Either the cut graph of the part is short, or a path of the whole
graph that is at most two units longer than a geodesic passes through a vertex visited between the
part and a position of least label, and also before the part or after that position.
-/

@[expose] public section

namespace BrownianMap

variable {V : Type*} {c : ℕ → V} {N a M m t t' r : ℕ} {ℓ : V → ℤ} {G : SimpleGraph (Option V)}

/-- The point of the cut graph of the part `c a, …, c (a + M)` of a contour that corresponds to
the position `t ≥ a`: the vertex visited at `t` if `t ≤ a + M`, and otherwise the vertex of the
right boundary with the label of the vertex visited at `t`. -/
def segmentPoint (c : ℕ → V) (ℓ : V → ℤ) (a M t : ℕ) :
    {v : V // ∃ q ≤ M, c (a + q) = v} ⊕ ℕ :=
  if t ≤ a + M then .inl (contourSegment c a M (t - a))
  else cutRight (contourSegment c a M) M (ℓ (c a) - ℓ (c t)).toNat

/-- The position `t` is in the part `c a, …, c (a + M)` of the contour, or its label is met at
`t` for the first time after this part. -/
def IsSegmentTime (c : ℕ → V) (ℓ : V → ℤ) (a M t : ℕ) : Prop :=
  a ≤ t ∧ (t ≤ a + M ∨ ∀ p, a + M ≤ p → p < t → ℓ (c t) < ℓ (c p))

/-- A position at most `N` has the same value as its residue modulo `N`. -/
private lemma c_mod_le (h : IsLabelledContour c N ℓ) {q : ℕ} (hq : q ≤ N) :
    c (q % N) = c q := by
  rcases lt_or_eq_of_le hq with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]
  · subst heq
    rw [Nat.mod_self, h.last]

/-- **The left boundary of a part.** A first visit, within the part, of a label `r` below that of
its root is the point of height `-r` from the root on the left boundary. -/
theorem cutLeft_contourSegment_eq_segmentPoint (hat : a ≤ t) (ht : t ≤ a + M)
    (hlt : ∀ p, a ≤ p → p < t → ℓ (c t) < ℓ (c p))
    (hr : ℓ (c t) = ℓ (c a) - r) :
    cutLeft (contourSegment c a M) M (ℓ ∘ Subtype.val) r = segmentPoint c ℓ a M t := by
  set s := contourSegment c a M with hs
  let S : Set ℕ := {p | cutLabelAt s M (ℓ ∘ Subtype.val) p =
    (ℓ ∘ Subtype.val) (s 0) - (r : ℤ)}
  have hroot : (ℓ ∘ Subtype.val) (s 0) = ℓ (c a) := by
    change ℓ (s 0 : V) = ℓ (c a)
    rw [coe_contourSegment c a (Nat.zero_le M), add_zero]
  have hmem : t - a ∈ S := by
    change cutLabelAt s M (ℓ ∘ Subtype.val) (t - a) =
      (ℓ ∘ Subtype.val) (s 0) - (r : ℤ)
    rw [cutLabelAt_of_le s M (ℓ ∘ Subtype.val) (by omega)]
    change ℓ (s (t - a) : V) = (ℓ ∘ Subtype.val) (s 0) - (r : ℤ)
    rw [coe_contourSegment c a (by omega : t - a ≤ M), Nat.add_sub_of_le hat, hroot, hr]
  have hsInf : sInf S = t - a := by
    apply le_antisymm (Nat.sInf_le hmem)
    refine le_csInf ⟨t - a, hmem⟩ ?_
    intro p hp
    by_contra hplt
    have hpM : p ≤ M := by omega
    have hpmem : cutLabelAt s M (ℓ ∘ Subtype.val) p =
        (ℓ ∘ Subtype.val) (s 0) - (r : ℤ) := hp
    rw [cutLabelAt_of_le s M (ℓ ∘ Subtype.val) hpM] at hpmem
    change ℓ (s p : V) = (ℓ ∘ Subtype.val) (s 0) - (r : ℤ) at hpmem
    rw [coe_contourSegment c a hpM, hroot, ← hr] at hpmem
    have hltp := hlt (a + p) (Nat.le_add_right a p) (by omega)
    omega
  have hcut : cutLeft s M (ℓ ∘ Subtype.val) r = cutVertex s M (t - a) := by
    unfold cutLeft
    rw [show sInf {p | cutLabelAt s M (ℓ ∘ Subtype.val) p =
      (ℓ ∘ Subtype.val) (s 0) - (r : ℤ)} = t - a from hsInf]
  rw [hcut, cutVertex_of_le s M (by omega : t - a ≤ M), hs]
  simp only [segmentPoint, ht, ↓reduceIte]

/-- **The right boundary of a part.** A first visit after the part of a label `r` below that of its
root corresponds to the point `r` steps down the right boundary. -/
theorem cutRight_contourSegment_eq_segmentPoint (ha : c a = c (a + M)) (ht : a + M ≤ t)
    (hlt : ∀ p, a + M ≤ p → p < t → ℓ (c t) < ℓ (c p))
    (hr : ℓ (c t) = ℓ (c a) - r) :
    cutRight (contourSegment c a M) M r = segmentPoint c ℓ a M t := by
  by_cases hM : t ≤ a + M
  · have htM : t = a + M := le_antisymm hM ht
    subst htM
    have hr0 : (r : ℤ) = 0 := by
      rw [← ha] at hr
      omega
    have hr0' : r = 0 := by exact_mod_cast hr0
    subst hr0'
    have hsub : a + M - a = M := by omega
    rw [cutRight_zero]
    simp only [segmentPoint, hM, ↓reduceIte, hsub]
  · have hge : (ℓ (c a) - ℓ (c t)).toNat = r := by
      have : ℓ (c a) - ℓ (c t) = (r : ℤ) := by omega
      rw [this, Int.toNat_natCast]
    simp only [segmentPoint, hM, ↓reduceIte, hge]

/-- The labels of the points of the cut graph of a part of a contour. -/
theorem IsLabelledContour.cutLabel_segmentPoint (h : IsLabelledContour c N ℓ)
    (ha : c a = c (a + M)) (hN : a + M ≤ N)
    (ht : IsSegmentTime c ℓ a M t) :
    cutLabel (contourSegment c a M) (ℓ ∘ Subtype.val) (segmentPoint c ℓ a M t) = ℓ (c t) := by
  set s := contourSegment c a M with hs
  have h' : IsLabelledContour s M (ℓ ∘ Subtype.val) :=
    h.isLabelledContour_contourSegment hN ha
  obtain ⟨hat, hcase⟩ := ht
  by_cases hle : t ≤ a + M
  · simp only [segmentPoint, hle, ↓reduceIte, cutLabel_inl]
    change ℓ (s (t - a) : V) = ℓ (c t)
    rw [coe_contourSegment c a (by omega : t - a ≤ M), Nat.add_sub_of_le hat]
  · have hlt : ∀ p, a + M ≤ p → p < t → ℓ (c t) < ℓ (c p) := by
      rcases hcase with htM | hlt
      · omega
      · exact hlt
    have hlt0 : ℓ (c t) < ℓ (c (a + M)) := hlt (a + M) le_rfl (by omega)
    have hlt1 : ℓ (c t) < ℓ (c a) := by
      rw [← ha] at hlt0
      exact hlt0
    set r₀ := (ℓ (c a) - ℓ (c t)).toNat with hr₀
    have hcast : (r₀ : ℤ) = ℓ (c a) - ℓ (c t) := by
      dsimp only [r₀]
      exact Int.toNat_of_nonneg (by omega)
    simp only [segmentPoint, hle, ↓reduceIte]
    have hcut : cutLabel s (ℓ ∘ Subtype.val) (cutRight s M r₀) = ℓ (c a) - (r₀ : ℤ) := by
      have := h'.cutLabelAt_add r₀
      change cutLabelAt s M (ℓ ∘ Subtype.val) (M + r₀) = _
      rw [this]
      change (ℓ ∘ Subtype.val) (s 0) - (r₀ : ℤ) = _
      congr 1
    rw [hcut, hcast]
    omega

private lemma blockMap_segmentPoint (ha : c a = c (a + M))
    (ht : IsSegmentTime c ℓ a M t) (htN : t ≤ N) :
    blockMap c N ℓ M a (Subtype.val : {v : V // ∃ q ≤ M, c (a + q) = v} → V)
      (segmentPoint c ℓ a M t) = .inl (c t) := by
  obtain ⟨hat, hcase⟩ := ht
  by_cases hle : t ≤ a + M
  · simp only [segmentPoint, hle, ↓reduceIte, blockMap, Sum.elim_inl]
    congr 1
    rw [coe_contourSegment c a (by omega : t - a ≤ M), Nat.add_sub_of_le hat]
  · have hgt : a + M < t := lt_of_not_ge hle
    have hlt : ∀ p, a + M ≤ p → p < t → ℓ (c t) < ℓ (c p) := by
      rcases hcase with htM | hlt
      · omega
      · exact hlt
    have hlt0 : ℓ (c t) < ℓ (c a) := by
      have := hlt (a + M) le_rfl hgt
      rwa [← ha] at this
    set r₀ := (ℓ (c a) - ℓ (c t)).toNat with hr₀
    have hcast : (r₀ : ℤ) = ℓ (c a) - ℓ (c t) := by
      dsimp only [r₀]
      exact Int.toNat_of_nonneg (by omega)
    have hrpos : 0 < r₀ := by omega
    obtain ⟨r', hr'⟩ : ∃ r', r₀ = r' + 1 := ⟨r₀ - 1, by omega⟩
    have hsp : segmentPoint c ℓ a M t =
        cutVertex (contourSegment c a M) M (M + r₀) := by
      simp only [segmentPoint, hle, ↓reduceIte, cutRight, hr₀]
    rw [hsp, hr']
    have hcr : cutVertex (contourSegment c a M) M (M + (r' + 1)) = .inr r' :=
      cutRight_add_one (contourSegment c a M) M r'
    rw [hcr]
    unfold blockMap
    simp only [Sum.elim_inr]
    let T : Set ℕ := {p | a + M ≤ p ∧
      cutLabelAt c N ℓ p = ℓ (c (a + M)) - (r' : ℤ) - 1}
    have hrel : ℓ (c (a + M)) - (r' : ℤ) - 1 = ℓ (c t) := by
      rw [← ha]
      omega
    have hmemT : t ∈ T := by
      refine ⟨le_of_lt hgt, ?_⟩
      rw [cutLabelAt_of_le c N ℓ htN, hrel]
    have hsInfT : sInf T = t := by
      apply le_antisymm (Nat.sInf_le hmemT)
      refine le_csInf ⟨t, hmemT⟩ ?_
      intro p hp
      by_contra hplt
      have hpN : p ≤ N := by omega
      have hltp := hlt p hp.1 (by omega)
      have hlabel : cutLabelAt c N ℓ p = ℓ (c p) := cutLabelAt_of_le c N ℓ hpN
      have hpeq : cutLabelAt c N ℓ p = ℓ (c t) := by
        rw [hp.2, hrel]
      rw [hlabel] at hpeq
      omega
    rw [show sInf T = t from hsInfT, cutVertex_of_le c N htN]

private lemma dist_blockMap_le {W : Type*} {c' : ℕ → W} {f : W → V}
    (h : IsLabelledContour c N ℓ) (hf : IsContourBlock c N c' M a f)
    (h' : IsLabelledContour c' M (ℓ ∘ f)) (x y : W ⊕ ℕ) :
    (cutGraph c N ℓ).dist (blockMap c N ℓ M a f x) (blockMap c N ℓ M a f y) ≤
      (cutGraph c' M (ℓ ∘ f)).dist x y := by
  have hconn := h'.connected_cutGraph
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
  have hmap : ∀ {u v : W ⊕ ℕ}, ∀ w : (cutGraph c' M (ℓ ∘ f)).Walk u v,
      ∃ w' : (cutGraph c N ℓ).Walk (blockMap c N ℓ M a f u)
        (blockMap c N ℓ M a f v), w'.length = w.length := by
    intro u v w
    induction w with
    | nil => exact ⟨.nil, rfl⟩
    | cons hadj p ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(IsContourBlock.adj_blockMap h hf h' hadj).toWalk.append w',
        by simp [hw']⟩
  obtain ⟨w', hw'⟩ := hmap w
  rw [← hw]
  exact (SimpleGraph.dist_le w').trans (le_of_eq hw')

/-- **A part of a contour projects onto the whole graph**: distances in the graph drawn from all
corners are at most those of the cut graph of a part of the contour. -/
theorem IsLabelledContour.dist_le_dist_segmentPoint (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    (hG : IsCyclicCornerGraph c N ℓ G) (hmN : m ≤ N)
    (hM : a + M ≤ m) (ha : c a = c (a + M))
    (ht : IsSegmentTime c ℓ a M t) (htm : t ≤ m)
    (ht' : IsSegmentTime c ℓ a M t') (htm' : t' ≤ m) :
    G.dist (some (c t)) (some (c t')) ≤
      (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).dist
        (segmentPoint c ℓ a M t) (segmentPoint c ℓ a M t') := by
  have hMN : a + M ≤ N := le_trans hM hmN
  have htN : t ≤ N := le_trans htm hmN
  have ht'N : t' ≤ N := le_trans htm' hmN
  have hf : IsContourBlock c N (contourSegment c a M) M a Subtype.val :=
    h.isContourBlock_contourSegment hMN ha
  have hseg : IsLabelledContour (contourSegment c a M) M (ℓ ∘ Subtype.val) :=
    h.isLabelledContour_contourSegment hMN ha
  have hbmt := blockMap_segmentPoint ha ht htN
  have hbmt' := blockMap_segmentPoint ha ht' ht'N
  let f : {v : V // ∃ q ≤ M, c (a + q) = v} → V := Subtype.val
  have hbmt_f : blockMap c N ℓ M a f (segmentPoint c ℓ a M t) = .inl (c t) := hbmt
  have hbmt'_f : blockMap c N ℓ M a f (segmentPoint c ℓ a M t') = .inl (c t') := hbmt'
  have hproj := dist_cutProj_le h hN hG
    (blockMap c N ℓ M a f (segmentPoint c ℓ a M t))
    (blockMap c N ℓ M a f (segmentPoint c ℓ a M t'))
  have hbm := dist_blockMap_le h hf hseg
    (segmentPoint c ℓ a M t) (segmentPoint c ℓ a M t')
  calc G.dist (some (c t)) (some (c t'))
      = G.dist (cutProj c N ℓ (blockMap c N ℓ M a f (segmentPoint c ℓ a M t)))
          (cutProj c N ℓ (blockMap c N ℓ M a f (segmentPoint c ℓ a M t'))) := by
        rw [hbmt_f, hbmt'_f]
        rfl
    _ ≤ (cutGraph c N ℓ).dist (blockMap c N ℓ M a f (segmentPoint c ℓ a M t))
          (blockMap c N ℓ M a f (segmentPoint c ℓ a M t')) := hproj
    _ ≤ (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).dist
          (segmentPoint c ℓ a M t) (segmentPoint c ℓ a M t') := hbm

private lemma dist_add_dist_le_of_mem_support {α : Type*} {H : SimpleGraph α} {u v z : α}
    (ω : H.Walk u v) (hz : z ∈ ω.support) :
    H.dist u z + H.dist z v ≤ ω.length := by
  obtain ⟨i, hi, hile⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  have h1 : H.dist u z ≤ i := by
    rw [← hi]
    have hle := SimpleGraph.dist_le (ω.take i)
    rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hile] at hle
    exact hle
  have h2 : H.dist z v ≤ ω.length - i := by
    rw [← hi]
    have hle := SimpleGraph.dist_le (ω.drop i)
    rw [SimpleGraph.Walk.drop_length] at hle
    exact hle
  omega

private lemma dist_sum_le_of_mem {α : Type*} {H : SimpleGraph α} {u v x w : α}
    (hconn : H.Connected) (ω : H.Walk u v) (hx : x ∈ ω.support)
    (hwx : H.Adj w x) :
    H.dist u w + H.dist w v ≤ ω.length + 2 := by
  have hsum := dist_add_dist_le_of_mem_support ω hx
  have hw1 : H.dist w x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwx
  have hxw : H.dist x w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwx.symm
  have h1 : H.dist u w ≤ H.dist u x + 1 := by
    have := hconn.dist_triangle (u := u) (v := x) (w := w)
    omega
  have h2 : H.dist w v ≤ 1 + H.dist x v := by
    have := hconn.dist_triangle (u := w) (v := x) (w := v)
    omega
  omega

private lemma dist_segmentPoint_le_or_rot {d : ℕ → V} {K : ℕ} {L : V → ℤ}
    {H : SimpleGraph (Option V)} (h : IsLabelledContour d K L) (hK : 0 < K)
    (hG : IsCyclicCornerGraph d K L H) (hmin0 : ∀ v, L (d 0) ≤ L v)
    {a M x y : ℕ} (hMN : a + M ≤ K) (ha : d a = d (a + M))
    (hax : a ≤ x) (hxK : x ≤ K) (hay : a ≤ y) (hyK : y ≤ K) :
    (cutGraph (contourSegment d a M) M (L ∘ Subtype.val)).dist
        (segmentPoint d L a M x) (segmentPoint d L a M y) ≤
      H.dist (some (d x)) (some (d y)) ∨
    ∃ k, a + M ≤ k ∧ k ≤ K ∧ (∃ p ≤ a, d p = d k) ∧
      H.dist (some (d x)) (some (d k)) + H.dist (some (d k)) (some (d y)) ≤
        H.dist (some (d x)) (some (d y)) + 2 := by
  have hconn : H.Connected := IsCyclicCornerGraph.connected h hK hG
  obtain ⟨ω, hωlen⟩ := hconn.exists_walk_length_eq_dist (some (d x)) (some (d y))
  by_cases hnone : none ∈ ω.support
  · refine Or.inr ⟨K, by omega, le_rfl, ⟨0, Nat.zero_le a, h.last.symm⟩, ?_⟩
    have hAdj0 : H.Adj (some (d 0)) none :=
      (hG (some (d 0)) none).2 ⟨0, hK, Or.inl ⟨rfl, hmin0⟩⟩
    have hkey := dist_sum_le_of_mem hconn ω hnone hAdj0
    rw [hωlen] at hkey
    rw [h.last]
    exact hkey
  · by_cases hforb : ∃ u ∈ ω.support, ∃ v, u = some v ∧ v ≠ d a ∧
        ∃ p q, p ≤ a ∧ a + M ≤ q ∧ q ≤ K ∧ d p = v ∧ d q = v
    · rcases hforb with ⟨u, hu, v, huv, hne, p, q, hp, hq, hqK, hdp, hdq⟩
      rw [huv] at hu
      have hkey := dist_add_dist_le_of_mem_support ω hu
      rw [← hdq] at hkey
      refine Or.inr ⟨q, hq, hqK, ⟨p, hp, hdp.trans hdq.symm⟩, ?_⟩
      rw [hωlen] at hkey
      omega
    · left
      have hωprop : ∀ w ∈ ω.support, ∃ v, w = some v ∧
          ∀ p q, p ≤ a → a + M ≤ q → q ≤ K → d p = v → d q = v → v = d a := by
        intro w hw
        cases w with
        | none => exact absurd hw hnone
        | some v =>
          refine ⟨v, rfl, ?_⟩
          intro p q hp hq hqK hdp hdq
          by_contra hne
          exact hforb ⟨some v, hw, v, rfl, hne, p, q, hp, hq, hqK, hdp, hdq⟩
      have hpoint : ∀ z, a ≤ z → z ≤ K →
          (∀ p q, p ≤ a → a + M ≤ q → q ≤ K → d p = d z → d q = d z → d z = d a) →
          segmentRetract d L a M (d z) = segmentPoint d L a M z := by
        intro z haz hzK hz
        by_cases hzM : z ≤ a + M
        · have hzeq : d z = d (a + (z - a)) := by rw [Nat.add_sub_of_le haz]
          rw [hzeq, segmentRetract_inside d L a M (z - a) (by omega)]
          simp only [segmentPoint, hzM, ↓reduceIte]
        · have hzlt : a + M < z := lt_of_not_ge hzM
          rw [segmentRetract_right h hMN ha hz (le_of_lt hzlt) hzK rfl]
          simp only [segmentPoint, hzM, ↓reduceIte]
      have hx_no : ∀ p q, p ≤ a → a + M ≤ q → q ≤ K → d p = d x → d q = d x →
          d x = d a := by
        intro p q hp hq hqK hdp hdq
        by_contra hne
        exact hforb ⟨some (d x), SimpleGraph.Walk.start_mem_support ω, d x, rfl, hne,
          p, q, hp, hq, hqK, hdp, hdq⟩
      have hy_no : ∀ p q, p ≤ a → a + M ≤ q → q ≤ K → d p = d y → d q = d y →
          d y = d a := by
        intro p q hp hq hqK hdp hdq
        by_contra hne
        exact hforb ⟨some (d y), SimpleGraph.Walk.end_mem_support ω, d y, rfl, hne,
          p, q, hp, hq, hqK, hdp, hdq⟩
      have hpx := hpoint x hax hxK hx_no
      have hpy := hpoint y hay hyK hy_no
      have hdist := h.dist_segmentRetract_le hG hmin0 hMN ha ω hωprop
      rw [hpx, hpy] at hdist
      rw [hωlen] at hdist
      exact hdist

/-- **Comparison of a part of a contour with the whole graph.** Either the distance in the cut
graph of a part of the contour is at most that in the graph drawn from all corners, or a path
through some vertex is at most two units longer than a geodesic, this vertex being visited at a
position `k` between this part and a position `m` of least label, and also before this part or after
`m`. -/
theorem IsLabelledContour.dist_segmentPoint_le_or (h : IsLabelledContour c N ℓ) (hN : 0 < N)
    (hG : IsCyclicCornerGraph c N ℓ G) (hmin : ∀ v, ℓ (c m) ≤ ℓ v) (hmN : m ≤ N)
    (hM : a + M ≤ m) (ha : c a = c (a + M))
    (ht : IsSegmentTime c ℓ a M t) (htm : t ≤ m)
    (ht' : IsSegmentTime c ℓ a M t') (htm' : t' ≤ m) :
    (cutGraph (contourSegment c a M) M (ℓ ∘ Subtype.val)).dist
        (segmentPoint c ℓ a M t) (segmentPoint c ℓ a M t') ≤
      G.dist (some (c t)) (some (c t')) ∨
    ∃ k, a + M ≤ k ∧ k ≤ m ∧
      ((∃ p ≤ a, c p = c k) ∨ ∃ p, m ≤ p ∧ p ≤ N ∧ c p = c k) ∧
      G.dist (some (c t)) (some (c k)) + G.dist (some (c k)) (some (c t')) ≤
        G.dist (some (c t)) (some (c t')) + 2 := by
  let d : ℕ → V := fun p => c ((m + p) % N)
  let a₁ : ℕ := a + N - m
  let t₁ : ℕ := t + N - m
  let t'₁ : ℕ := t' + N - m
  obtain ⟨hat, hcase⟩ := ht
  obtain ⟨hat', hcase'⟩ := ht'
  have hMN : a + M ≤ N := le_trans hM hmN
  have hrot : IsLabelledContour d N ℓ := h.rotate hN m
  have hGrot : IsCyclicCornerGraph d N ℓ G :=
    (isCyclicCornerGraph_rotate_iff h hN m).mpr hG
  have hd0 : d 0 = c m := by
    dsimp only [d]
    rw [Nat.add_zero]
    exact c_mod_le h hmN
  have hmin0 : ∀ v, ℓ (d 0) ≤ ℓ v := fun v => by
    rw [hd0]
    exact hmin v
  have hda₁ : d a₁ = c a := by
    dsimp only [d]
    have hsum : m + a₁ = a + N := by dsimp only [a₁]; omega
    rw [hsum, Nat.add_mod_right]
    exact c_mod_le h (le_trans (Nat.le_add_right a M) hMN)
  have hda₁M : d (a₁ + M) = c (a + M) := by
    dsimp only [d]
    have hsum : m + (a₁ + M) = (a + M) + N := by dsimp only [a₁]; omega
    rw [hsum, Nat.add_mod_right]
    exact c_mod_le h hMN
  have ha₁ : d a₁ = d (a₁ + M) := by rw [hda₁, hda₁M, ha]
  have hMN₁ : a₁ + M ≤ N := by dsimp only [a₁]; omega
  have hdt₁ : d t₁ = c t := by
    dsimp only [d]
    have hsum : m + t₁ = t + N := by dsimp only [t₁]; omega
    rw [hsum, Nat.add_mod_right]
    exact c_mod_le h (le_trans htm hmN)
  have hdt'₁ : d t'₁ = c t' := by
    dsimp only [d]
    have hsum : m + t'₁ = t' + N := by dsimp only [t'₁]; omega
    rw [hsum, Nat.add_mod_right]
    exact c_mod_le h (le_trans htm' hmN)
  have hat₁ : a₁ ≤ t₁ := by dsimp only [a₁, t₁]; omega
  have ht₁N : t₁ ≤ N := by dsimp only [t₁]; omega
  have hat'₁ : a₁ ≤ t'₁ := by dsimp only [a₁, t'₁]; omega
  have ht'₁N : t'₁ ≤ N := by dsimp only [t'₁]; omega
  let s : ℕ → {v : V // ∃ q ≤ M, c (a + q) = v} := contourSegment c a M
  let s₁ : ℕ → {v : V // ∃ q ≤ M, d (a₁ + q) = v} := contourSegment d a₁ M
  have hseg : IsLabelledContour s M (ℓ ∘ Subtype.val) :=
    h.isLabelledContour_contourSegment hMN ha
  have hseg₁ : IsLabelledContour s₁ M (ℓ ∘ Subtype.val) :=
    hrot.isLabelledContour_contourSegment hMN₁ ha₁
  have hval : ∀ p ≤ M, (s p : V) = (s₁ p : V) := by
    intro p hp
    dsimp only [s, s₁]
    rw [coe_contourSegment c a hp, coe_contourSegment d a₁ hp]
    dsimp only [d]
    have hsum : m + (a₁ + p) = a + p + N := by dsimp only [a₁]; omega
    rw [hsum, Nat.add_mod_right]
    exact (c_mod_le h (by omega : a + p ≤ N)).symm
  have hs : IsSameContour s (ℓ ∘ Subtype.val) s₁ (ℓ ∘ Subtype.val) M 0 :=
    { eq_iff := fun p q hp hq => by
        constructor
        · intro hpq
          apply Subtype.ext
          rw [← hval p hp, ← hval q hq]
          exact congrArg Subtype.val hpq
        · intro hpq
          apply Subtype.ext
          rw [hval p hp, hval q hq]
          exact congrArg Subtype.val hpq
      label_eq := fun p hp => by
        simp only [Function.comp_apply, add_zero]
        rw [hval p hp] }
  have hsp_t : IsSameContour.sumEquiv hs hseg hseg₁ (segmentPoint c ℓ a M t) =
      segmentPoint d ℓ a₁ M t₁ := by
    by_cases htM : t ≤ a + M
    · have hsub : t₁ - a₁ = t - a := by dsimp only [t₁, a₁]; omega
      have ha₁t₁ : a₁ ≤ t₁ := hat₁
      have ht₁M : t₁ ≤ a₁ + M := by omega
      have hu : segmentPoint c ℓ a M t = cutVertex s M (t - a) := by
        simp only [segmentPoint, htM, ↓reduceIte]
        dsimp only [s]
        exact (cutVertex_of_le (contourSegment c a M) M (by omega : t - a ≤ M)).symm
      have hu₁ : segmentPoint d ℓ a₁ M t₁ = cutVertex s₁ M (t - a) := by
        simp only [segmentPoint, ht₁M, ↓reduceIte]
        rw [hsub]
        dsimp only [s₁]
        exact (cutVertex_of_le (contourSegment d a₁ M) M (by omega : t - a ≤ M)).symm
      rw [hu, hu₁]
      exact IsSameContour.sumEquiv_cutVertex hs hseg hseg₁ (t - a)
    · have ht₁M : ¬ t₁ ≤ a₁ + M := by
        dsimp only [t₁, a₁]
        omega
      have hu : segmentPoint c ℓ a M t =
          cutVertex s M (M + (ℓ (c a) - ℓ (c t)).toNat) := by
        simp only [segmentPoint, htM, ↓reduceIte, cutRight]
        dsimp only [s]
      have hu₁ : segmentPoint d ℓ a₁ M t₁ =
          cutVertex s₁ M (M + (ℓ (c a) - ℓ (c t)).toNat) := by
        simp only [segmentPoint, ht₁M, ↓reduceIte, cutRight]
        rw [hda₁, hdt₁]
      rw [hu, hu₁]
      exact IsSameContour.sumEquiv_cutVertex hs hseg hseg₁
        (M + (ℓ (c a) - ℓ (c t)).toNat)
  have hsp_t' : IsSameContour.sumEquiv hs hseg hseg₁ (segmentPoint c ℓ a M t') =
      segmentPoint d ℓ a₁ M t'₁ := by
    by_cases htM : t' ≤ a + M
    · have hsub : t'₁ - a₁ = t' - a := by dsimp only [t'₁, a₁]; omega
      have ht₁M : t'₁ ≤ a₁ + M := by omega
      have hu : segmentPoint c ℓ a M t' = cutVertex s M (t' - a) := by
        simp only [segmentPoint, htM, ↓reduceIte]
        dsimp only [s]
        exact (cutVertex_of_le (contourSegment c a M) M (by omega : t' - a ≤ M)).symm
      have hu₁ : segmentPoint d ℓ a₁ M t'₁ = cutVertex s₁ M (t' - a) := by
        simp only [segmentPoint, ht₁M, ↓reduceIte]
        rw [hsub]
        dsimp only [s₁]
        exact (cutVertex_of_le (contourSegment d a₁ M) M (by omega : t' - a ≤ M)).symm
      rw [hu, hu₁]
      exact IsSameContour.sumEquiv_cutVertex hs hseg hseg₁ (t' - a)
    · have ht₁M : ¬ t'₁ ≤ a₁ + M := by
        dsimp only [t'₁, a₁]
        omega
      have hu : segmentPoint c ℓ a M t' =
          cutVertex s M (M + (ℓ (c a) - ℓ (c t')).toNat) := by
        simp only [segmentPoint, htM, ↓reduceIte, cutRight]
        dsimp only [s]
      have hu₁ : segmentPoint d ℓ a₁ M t'₁ =
          cutVertex s₁ M (M + (ℓ (c a) - ℓ (c t')).toNat) := by
        simp only [segmentPoint, ht₁M, ↓reduceIte, cutRight]
        rw [hda₁, hdt'₁]
      rw [hu, hu₁]
      exact IsSameContour.sumEquiv_cutVertex hs hseg hseg₁
        (M + (ℓ (c a) - ℓ (c t')).toNat)
  have hdist_eq :
      (cutGraph s₁ M (ℓ ∘ Subtype.val)).dist
          (segmentPoint d ℓ a₁ M t₁) (segmentPoint d ℓ a₁ M t'₁) =
        (cutGraph s M (ℓ ∘ Subtype.val)).dist
          (segmentPoint c ℓ a M t) (segmentPoint c ℓ a M t') := by
    rw [← hsp_t, ← hsp_t']
    exact IsSameContour.dist_eq_sumEquiv hs hseg hseg₁ _ _
  have hrot_res := dist_segmentPoint_le_or_rot hrot hN hGrot hmin0 hMN₁ ha₁
    hat₁ ht₁N hat'₁ ht'₁N
  rcases hrot_res with hle | ⟨k₁, hk₁M, hk₁N, ⟨p₁, hp₁, hp₁eq⟩, hineq⟩
  · left
    rw [hdt₁, hdt'₁] at hle
    rw [hdist_eq] at hle
    exact hle
  · right
    have hmk_ge : N ≤ m + k₁ := by
      dsimp only [a₁] at hk₁M
      omega
    have hk_ge : a + M ≤ m + k₁ - N := by
      dsimp only [a₁] at hk₁M
      omega
    have hk_le : m + k₁ - N ≤ m := by omega
    have hck : d k₁ = c (m + k₁ - N) := by
      dsimp only [d]
      have hmod : (m + k₁) % N = (m + k₁ - N) % N := by
        have hsum : m + k₁ = (m + k₁ - N) + N := by omega
        calc (m + k₁) % N = ((m + k₁ - N) + N) % N :=
              congrArg (fun x => x % N) hsum
          _ = (m + k₁ - N) % N := Nat.add_mod_right _ _
      rw [hmod]
      exact c_mod_le h (le_trans hk_le hmN)
    refine ⟨m + k₁ - N, hk_ge, hk_le, ?_, ?_⟩
    · rcases lt_or_ge (m + p₁) N with hlt | hge
      · right
        refine ⟨m + p₁, Nat.le_add_right m p₁, by omega, ?_⟩
        have hdp : d p₁ = c (m + p₁) := by
          dsimp only [d]
          rw [Nat.mod_eq_of_lt hlt]
        calc c (m + p₁) = d p₁ := hdp.symm
          _ = d k₁ := hp₁eq
          _ = c (m + k₁ - N) := hck
      · left
        have hp_le_a : m + p₁ - N ≤ a := by
          dsimp only [a₁] at hp₁
          omega
        refine ⟨m + p₁ - N, hp_le_a, ?_⟩
        have hdp : d p₁ = c (m + p₁ - N) := by
          dsimp only [d]
          have hmod : (m + p₁) % N = (m + p₁ - N) % N := by
            have hsum : m + p₁ = (m + p₁ - N) + N := by omega
            calc (m + p₁) % N = ((m + p₁ - N) + N) % N :=
                  congrArg (fun x => x % N) hsum
              _ = (m + p₁ - N) % N := Nat.add_mod_right _ _
          rw [hmod]
          exact c_mod_le h (by omega : m + p₁ - N ≤ N)
        calc c (m + p₁ - N) = d p₁ := hdp.symm
          _ = d k₁ := hp₁eq
          _ = c (m + k₁ - N) := hck
    · rw [hdt₁, hdt'₁, hck] at hineq
      exact hineq

end BrownianMap

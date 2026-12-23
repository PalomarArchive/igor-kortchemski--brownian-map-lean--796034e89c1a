/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.UpperMass
public import BrownianMap.Snake.RerootLimit
public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Geometry.TreeArc
public import BrownianMap.Geometry.AncestralLine
public import BGW.ContinuumTrees.CodingReroot
public import BGW.ContinuumTrees.CodingRealTree
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Topology.Bases

/-!
# Mass near all levels in all components

We show that, for a limit of rescaled codes of uniform increment trees, almost surely, for every
point `c`, every component of the complement of `c` in the tree (here the component of the point
visited at a time `u`) and every level `x` between the least label of this component and the label
of `c`, the points of this component with label at most `x + ε` whose path to `c` stays above `x`
have a mass that is large compared to `ε ^ (7 / 2)`. The proof reroots at a nearby time `u₀`,
applies the subtree estimate at `u₀`, and transfers the resulting set back by the
measure-preserving circular shift.
-/

@[expose] public section

open Filter Topology MeasureTheory BGW BGW.ContinuumTrees.Coding BGW.ContinuumTrees.RealTree
open scoped unitInterval

namespace BrownianMap

private lemma codingDist_fourPoint (e : C(I, ℝ)) (s t u v : I) :
    codingDist e s t + codingDist e u v ≤
      max (codingDist e s u + codingDist e t v) (codingDist e s v + codingDist e t u) := by
  simpa only [dist_projection] using
    (fourPoint e) (projection e s) (projection e t) (projection e u) (projection e v)

private lemma codingDist_fourPoint_eq_of_gt {e : C(I, ℝ)} {a b c d : I}
    (h : codingDist e a c + codingDist e b d < codingDist e a b + codingDist e c d) :
    codingDist e a b + codingDist e c d = codingDist e a d + codingDist e b c := by
  have h1 := codingDist_fourPoint e a b c d
  have h2 := codingDist_fourPoint e a d b c
  rw [codingDist_comm e d c, codingDist_comm e d b] at h2
  have hAC : codingDist e a b + codingDist e c d ≤ codingDist e a d + codingDist e b c := by
    rcases le_max_iff.mp h1 with hB | hC
    · linarith
    · exact hC
  have hCA : codingDist e a d + codingDist e b c ≤ codingDist e a b + codingDist e c d := by
    rw [max_eq_left h.le] at h2
    exact h2
  exact le_antisymm hAC hCA

private lemma codingDist_congr {e : C(I, ℝ)} {a a' b b' : I}
    (ha : codingDist e a a' = 0) (hb : codingDist e b b' = 0) :
    codingDist e a b = codingDist e a' b' := by
  apply le_antisymm
  · calc codingDist e a b ≤ codingDist e a a' + codingDist e a' b :=
          codingDist_triangle e a a' b
      _ = codingDist e a' b := by rw [ha, zero_add]
      _ ≤ codingDist e a' b' + codingDist e b' b := codingDist_triangle e a' b' b
      _ = codingDist e a' b' := by rw [codingDist_comm e b' b, hb, add_zero]
  · calc codingDist e a' b' ≤ codingDist e a' a + codingDist e a b' :=
          codingDist_triangle e a' a b'
      _ = codingDist e a b' := by rw [codingDist_comm e a' a, ha, zero_add]
      _ ≤ codingDist e a b + codingDist e b b' := codingDist_triangle e a b b'
      _ = codingDist e a b := by rw [hb, add_zero]

private lemma codingDist_zero_left {g : C(I, ℝ)} (h0 : g 0 = 0) (hnonneg : ∀ t, 0 ≤ g t)
    (t : I) : codingDist g 0 t = g t := by
  have hmin : intervalMin g 0 t = 0 := by
    apply le_antisymm
    · have hle := intervalMin_le_left g 0 t
      rwa [h0] at hle
    · exact le_intervalMin g 0 t (fun r _ => hnonneg r)
  rw [codingDist, h0, hmin]
  ring

private lemma intervalMin_nonneg' {g : C(I, ℝ)} (hnonneg : ∀ t, 0 ≤ g t) (s t : I) :
    0 ≤ intervalMin g s t := by
  obtain ⟨r, _, hr⟩ := exists_intervalMin g s t
  rw [hr]
  exact hnonneg r

private lemma not_between_of_not_between_of_not_between {e : C(I, ℝ)} {a b t c : I}
    (h1 : codingDist e a b < codingDist e a c + codingDist e c b)
    (h2 : codingDist e b t < codingDist e b c + codingDist e c t) :
    codingDist e a t < codingDist e a c + codingDist e c t := by
  have h4 := codingDist_fourPoint e a t b c
  rw [codingDist_comm e t c, codingDist_comm e t b] at h4
  rcases le_max_iff.mp h4 with hB | hC
  · rw [codingDist_comm e c b] at h1
    linarith
  · linarith

private lemma between_of_between_and_not_between {e : C(I, ℝ)} {c c' t t₁ : I}
    (hc' : codingDist e c t₁ = codingDist e c c' + codingDist e c' t₁)
    (hnot : codingDist e t₁ t < codingDist e t₁ c' + codingDist e c' t) :
    codingDist e c t = codingDist e c c' + codingDist e c' t := by
  have hcomm : codingDist e t₁ c' = codingDist e c' t₁ := codingDist_comm e t₁ c'
  have hnot' := hnot
  rw [hcomm] at hnot'
  have hBltC : codingDist e c c' + codingDist e t₁ t <
      codingDist e c t₁ + codingDist e c' t := by linarith
  have heq := codingDist_fourPoint_eq_of_gt (e := e) (a := c) (b := t₁) (c := c') (d := t) hBltC
  rw [hcomm] at heq
  linarith

private lemma between_dichotomy {e : C(I, ℝ)} {c c' t s : I}
    (_hc'_t : codingDist e c t = codingDist e c c' + codingDist e c' t)
    (hs : codingDist e c s + codingDist e s t = codingDist e c t) :
    codingDist e c s + codingDist e s c' = codingDist e c c' ∨
      codingDist e c' s + codingDist e s t = codingDist e c' t := by
  have hW : codingDist e c t = codingDist e c s + codingDist e s t := hs.symm
  have h4 := codingDist_fourPoint e c t c' s
  rw [codingDist_comm e t s, codingDist_comm e t c', codingDist_comm e c' s] at h4
  rw [hW] at h4
  have htri1 : codingDist e c c' ≤ codingDist e c s + codingDist e s c' :=
    codingDist_triangle e c s c'
  have htri2 : codingDist e c' t ≤ codingDist e s c' + codingDist e s t := by
    have h := codingDist_triangle e c' s t
    rwa [codingDist_comm e c' s] at h
  have hBle : codingDist e c c' + codingDist e s t ≤
      codingDist e c s + codingDist e s t + codingDist e s c' := by linarith
  have hCle : codingDist e c s + codingDist e c' t ≤
      codingDist e c s + codingDist e s t + codingDist e s c' := by linarith
  rcases le_max_iff.mp h4 with hB | hC
  · left
    linarith
  · right
    rw [codingDist_comm e c' s]
    linarith

private lemma between_nested {e : C(I, ℝ)} {a b c s : I}
    (h1 : codingDist e a b + codingDist e b c = codingDist e a c)
    (h2 : codingDist e a s + codingDist e s b = codingDist e a b) :
    codingDist e a s + codingDist e s c = codingDist e a c ∧
      codingDist e s b + codingDist e b c = codingDist e s c := by
  have hle : codingDist e s c ≤ codingDist e s b + codingDist e b c :=
    codingDist_triangle e s b c
  have hx_eq : codingDist e s c = codingDist e s b + codingDist e b c := by
    by_cases hdsb : codingDist e s b = 0
    · have hle2 : codingDist e b c ≤ codingDist e b s + codingDist e s c :=
        codingDist_triangle e b s c
      rw [codingDist_comm e b s, hdsb, zero_add] at hle2
      rw [hdsb, zero_add] at hle
      linarith
    · have hpos : 0 < codingDist e s b :=
        lt_of_le_of_ne (codingDist_nonneg e s b) (Ne.symm hdsb)
      have h4 := codingDist_fourPoint e a c s b
      rw [codingDist_comm e c b, codingDist_comm e c s] at h4
      rcases le_max_iff.mp h4 with hB | hC
      · linarith
      · linarith
  constructor
  · rw [hx_eq, ← add_assoc, h2, h1]
  · exact hx_eq.symm

private lemma between_nested_right {e : C(I, ℝ)} {a b c r : I}
    (h1 : codingDist e a b + codingDist e b c = codingDist e a c)
    (h2 : codingDist e b r + codingDist e r c = codingDist e b c) :
    codingDist e a r + codingDist e r c = codingDist e a c ∧
      codingDist e a b + codingDist e b r = codingDist e a r := by
  have h1' : codingDist e c b + codingDist e b a = codingDist e c a := by
    rw [codingDist_comm e c b, codingDist_comm e b a, codingDist_comm e c a]
    linarith [h1]
  have h2' : codingDist e c r + codingDist e r b = codingDist e c b := by
    rw [codingDist_comm e c r, codingDist_comm e r b, codingDist_comm e c b]
    linarith [h2]
  obtain ⟨hA, hB⟩ := between_nested h1' h2'
  constructor
  · have hA' : codingDist e r c + codingDist e a r = codingDist e a c := by
      rw [codingDist_comm e r c, codingDist_comm e a r, codingDist_comm e a c]
      linarith [hA]
    linarith [hA']
  · have hB' : codingDist e b r + codingDist e a b = codingDist e a r := by
      rw [codingDist_comm e b r, codingDist_comm e a b, codingDist_comm e a r]
      linarith [hB]
    linarith [hB']

private lemma codingDist_eq_zero_of_between_same_height {e : C(I, ℝ)} {a b s r : I}
    (h1 : codingDist e a s + codingDist e s b = codingDist e a b)
    (h2 : codingDist e a r + codingDist e r b = codingDist e a b)
    (h3 : codingDist e a s = codingDist e a r) :
    codingDist e s r = 0 := by
  have h4 := fourPoint e
  have hreal := isRealTree e
  obtain ⟨γ, hγ⟩ := (hreal (projection e a) (projection e b)).1
  have hsa : dist (projection e a) (projection e s) + dist (projection e s) (projection e b) =
      dist (projection e a) (projection e b) := by
    simpa only [dist_projection] using h1
  have hra : dist (projection e a) (projection e r) + dist (projection e r) (projection e b) =
      dist (projection e a) (projection e b) := by
    simpa only [dist_projection] using h2
  have hγs : γ (dist (projection e a) (projection e s)) = projection e s :=
    eq_of_dist_add_dist h4 hγ hsa
  have hγr : γ (dist (projection e a) (projection e r)) = projection e r :=
    eq_of_dist_add_dist h4 hγ hra
  have hdist : dist (projection e a) (projection e s) =
      dist (projection e a) (projection e r) := by
    simpa only [dist_projection] using h3
  have hproj : projection e s = projection e r := by
    rw [← hγs, ← hγr, hdist]
  exact (projection_eq_iff e s r).1 hproj

private lemma codingDist_of_ancestorTime_abs {g : C(I, ℝ)} {u v q : I}
    (hu : IsAncestorTime g u q) (hv : IsAncestorTime g v q) :
    codingDist g u v = |g u - g v| := by
  have hmin : intervalMin g u v = min (g u) (g v) := by
    apply le_antisymm
    · exact le_min (intervalMin_le_left g u v) (intervalMin_le_right g u v)
    · have hlow := min_intervalMin_le g u q v
      rw [← hu.2, intervalMin_comm g q v, ← hv.2] at hlow
      exact hlow
  rw [codingDist, hmin]
  rcases le_total (g u) (g v) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private lemma codingDist_of_ancestorTime {g : C(I, ℝ)} {s q : I} (hs : IsAncestorTime g s q) :
    codingDist g s q = g q - g s := by
  rw [codingDist, hs.2]
  ring

private lemma codingDist_ancestorTime_intervalMin {g : C(I, ℝ)} (h0 : g 0 = 0)
    (hnonneg : ∀ t, 0 ≤ g t) (q t : I) :
    codingDist g (ancestorTime g q (intervalMin g q t)) t = g t - intervalMin g q t ∧
      codingDist g q (ancestorTime g q (intervalMin g q t)) +
        codingDist g (ancestorTime g q (intervalMin g q t)) t = codingDist g q t := by
  set m : ℝ := intervalMin g q t with hm
  set p : I := ancestorTime g q m with hp
  have hm0 : 0 ≤ m := intervalMin_nonneg' hnonneg q t
  have hmq : m ≤ g q := intervalMin_le_left g q t
  have hp_anc : IsAncestorTime g p q := isAncestorTime_ancestorTime h0 q hm0
  have hp_g : g p = m := apply_ancestorTime h0 hm0 hmq
  have hd0p : codingDist g 0 p = m := by
    rw [codingDist_zero_left h0 hnonneg p, hp_g]
  have hd0q : codingDist g 0 q = g q := codingDist_zero_left h0 hnonneg q
  have hd0t : codingDist g 0 t = g t := codingDist_zero_left h0 hnonneg t
  have hdpq : codingDist g p q = g q - m := by
    rw [codingDist_of_ancestorTime hp_anc, hp_g]
  have hdqt : codingDist g q t = g q + g t - 2 * m := by
    rw [codingDist, ← hm]
  have h4 := codingDist_fourPoint g 0 q t p
  rw [hd0q, hd0p, hd0t, codingDist_comm g t p, codingDist_comm g q p, hdpq, hdqt] at h4
  have hxle : codingDist g p t ≤ g t - m := by
    rcases le_max_iff.mp h4 with hB | hC
    · linarith
    · linarith
  have hxtri : g t - m ≤ codingDist g p t := by
    have htri := codingDist_triangle g 0 p t
    rw [hd0p, hd0t] at htri
    linarith
  have hx : codingDist g p t = g t - m := le_antisymm hxle hxtri
  constructor
  · exact hx
  · rw [codingDist_comm g q p, hdpq, hx]
    linarith [hdqt]

private lemma codingDist_between_of_ancestorTime_le {g : C(I, ℝ)} (h0 : g 0 = 0)
    (hnonneg : ∀ t, 0 ≤ g t) {q t : I} {h : ℝ} {s' : I}
    (hs' : IsAncestorTime g s' q) (hs'_h : g s' = h)
    (hmle : intervalMin g q t ≤ h) :
    codingDist g q s' + codingDist g s' t = codingDist g q t := by
  have hm0 : 0 ≤ intervalMin g q t := intervalMin_nonneg' hnonneg q t
  have hmq : intervalMin g q t ≤ g q := intervalMin_le_left g q t
  set m : ℝ := intervalMin g q t with hm
  set p : I := ancestorTime g q m with hp
  have hp_anc : IsAncestorTime g p q := isAncestorTime_ancestorTime h0 q hm0
  have hp_g : g p = m := apply_ancestorTime h0 hm0 hmq
  have hmed := codingDist_ancestorTime_intervalMin h0 hnonneg q t
  rw [← hm, ← hp] at hmed
  have hqs' : codingDist g q s' = g q - h := by
    rw [codingDist_comm, codingDist_of_ancestorTime hs', hs'_h]
  have hpq : codingDist g p q = g q - m := by
    rw [codingDist_of_ancestorTime hp_anc, hp_g]
  have hs'p : codingDist g s' p = h - m := by
    rw [codingDist_of_ancestorTime_abs hs' hp_anc, hs'_h, hp_g,
      abs_of_nonneg (sub_nonneg.mpr hmle)]
  have hqp : codingDist g q s' + codingDist g s' p = codingDist g q p := by
    rw [hqs', hs'p, codingDist_comm g q p, hpq]
    linarith
  have hpq_t : codingDist g q p + codingDist g p t = codingDist g q t := hmed.2
  obtain ⟨h1, _⟩ := between_nested (e := g) (a := q) (b := p) (c := t) (s := s') hpq_t hqp
  exact h1

private lemma ancestorTime_intervalMin_lt_iff {g : C(I, ℝ)} (h0 : g 0 = 0)
    (hnonneg : ∀ t, 0 ≤ g t) {q t : I} {h : ℝ} {s' : I}
    (hs' : IsAncestorTime g s' q) (hs'_h : g s' = h) :
    h < intervalMin g q t ↔
      codingDist g q t < codingDist g q s' + codingDist g s' t := by
  constructor
  · intro hlt
    have hh0 : 0 ≤ h := by
      rw [← hs'_h]
      exact hnonneg s'
    have hh_le_gt : h ≤ g t :=
      le_of_lt (lt_of_lt_of_le hlt (intervalMin_le_right g q t))
    set s₀ : I := ancestorTime g q h with hs0
    have hs'_s0 : codingDist g s' s₀ = 0 := by
      have h := hs'.codingDist_ancestorTime
      rw [hs'_h] at h
      exact h
    have hs0_t : s₀ = ancestorTime g t h := ancestorTime_eq_of_lt hlt
    have hs0_anc_t : IsAncestorTime g s₀ t := by
      rw [hs0_t]
      exact isAncestorTime_ancestorTime h0 t hh0
    have hs0_g : g s₀ = h := by
      rw [hs0_t]
      exact apply_ancestorTime h0 hh0 hh_le_gt
    have hd_s0t : codingDist g s₀ t = g t - h := by
      rw [codingDist_of_ancestorTime hs0_anc_t, hs0_g]
    have hd_s't : codingDist g s' t = g t - h := by
      rw [codingDist_congr hs'_s0 (codingDist_self g t), hd_s0t]
    have hd_qs' : codingDist g q s' = g q - h := by
      rw [codingDist_comm, codingDist_of_ancestorTime hs', hs'_h]
    rw [hd_qs', hd_s't, codingDist]
    linarith
  · intro hlt
    by_contra hnot
    have hmle : intervalMin g q t ≤ h := le_of_not_gt hnot
    have heq := codingDist_between_of_ancestorTime_le h0 hnonneg hs' hs'_h hmle
    linarith

private lemma not_between_of_between_of_not_between {e : C(I, ℝ)} {c c' t t₁ : I}
    (hc' : codingDist e c t₁ = codingDist e c c' + codingDist e c' t₁)
    (hnot : codingDist e t₁ t < codingDist e t₁ c' + codingDist e c' t) :
    codingDist e t₁ t < codingDist e t₁ c + codingDist e c t := by
  have h1 : codingDist e c' t ≤ codingDist e c c' + codingDist e c t := by
    have h := codingDist_triangle e c' c t
    rwa [codingDist_comm e c' c] at h
  have h2 : codingDist e t₁ c = codingDist e c c' + codingDist e c' t₁ := by
    rw [codingDist_comm, hc']
  have h3 : codingDist e c' t₁ = codingDist e t₁ c' := codingDist_comm e c' t₁
  linarith

private lemma between_of_between_of_dist_lt {e : C(I, ℝ)} {c c' t₁ u₀ : I}
    (hc' : codingDist e c t₁ = codingDist e c c' + codingDist e c' t₁)
    (hlt : codingDist e u₀ c < codingDist e c c') :
    codingDist e u₀ t₁ = codingDist e u₀ c' + codingDist e c' t₁ := by
  have hcomm_c't₁ : codingDist e c' t₁ = codingDist e t₁ c' :=
    codingDist_comm e c' t₁
  have hcomm_ct₁ : codingDist e t₁ c = codingDist e c t₁ := codingDist_comm e t₁ c
  have hBA : ¬(codingDist e u₀ t₁ + codingDist e c c' ≤
      codingDist e u₀ c + codingDist e t₁ c') := by
    intro hle
    have htri : codingDist e c t₁ ≤ codingDist e c u₀ + codingDist e u₀ t₁ :=
      codingDist_triangle e c u₀ t₁
    rw [codingDist_comm e c u₀] at htri
    rw [hc', hcomm_c't₁] at htri
    have htri2 : codingDist e u₀ t₁ ≤ codingDist e u₀ c + codingDist e t₁ c' -
        codingDist e c c' := by linarith
    linarith
  have hBltA : codingDist e u₀ c + codingDist e t₁ c' <
      codingDist e u₀ t₁ + codingDist e c c' := lt_of_not_ge hBA
  have heq := codingDist_fourPoint_eq_of_gt (e := e) (a := u₀) (b := t₁) (c := c) (d := c') hBltA
  rw [hcomm_ct₁] at heq
  linarith

private lemma exists_rho_label_gt {e z : C(I, ℝ)}
    (hfib : ∀ s t, codingDist e s t = 0 → z s = z t) {c : I} {x : ℝ}
    (ht₁ : ∃ t₁ : I, z t₁ < x) (hx : x < z c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s : I, codingDist e c s < ρ → x < z s := by
  obtain ⟨t₁, ht₁z⟩ := ht₁
  let K : Set I := {s : I | z s ≤ x}
  have hKcompact : IsCompact K := (isClosed_le z.continuous continuous_const).isCompact
  have hKne : K.Nonempty := ⟨t₁, ht₁z.le⟩
  have hfcont : Continuous (fun s : I => codingDist e c s) := by
    exact (continuous_codingDist e).comp (continuous_const.prodMk continuous_id)
  obtain ⟨s₀, hs₀K, hs₀min⟩ := hKcompact.exists_isMinOn hKne hfcont.continuousOn
  have hmpos : 0 < codingDist e c s₀ := by
    have hnn := codingDist_nonneg e c s₀
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro hzero
    have hzero' : codingDist e s₀ c = 0 := by rwa [codingDist_comm]
    have hzc : z s₀ = z c := hfib s₀ c hzero'
    have hle : z c ≤ x := by rw [← hzc]; exact hs₀K
    linarith
  refine ⟨codingDist e c s₀, hmpos, ?_⟩
  intro s hs
  by_contra hnot
  have hsK : s ∈ K := le_of_not_gt hnot
  have hmin : codingDist e c s₀ ≤ codingDist e c s := hs₀min hsK
  linarith

private def AboveGood (p : C(I, ℝ) × C(I, ℝ)) : Prop :=
  ∀ (q : I) (h x : ℝ), 0 ≤ h → h < p.1 q →
    x < p.2 (ancestorTime p.1 q h) →
    (∃ t, h < intervalMin p.1 q t ∧ p.2 t < x) →
    Tendsto (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real {t : I |
      h < intervalMin p.1 q t ∧ p.2 t ≤ x + ε ∧
      ∀ s, IsAncestorTime p.1 s t → h ≤ p.1 s → x < p.2 s}) (𝓝[>] 0) atTop

/-- **Mass near all levels in all components.** Almost surely, for all points `c`, all
components `C` of the complement of `c` in the tree (here the component of the point visited at
time `u`) and all levels `x` between the least label of `C` and the label of `c`, the points of
`C` with label at most `x + ε` whose segment to `c` stays above `x` have a mass that is large
compared to `ε ^ (7 / 2)`. -/
theorem IsScaledCodeLimit.ae_forall_tendsto_volume_component
    {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), ∀ (c u : I) (x : ℝ),
      0 < codingDist p.1 c u → x < p.2 c →
      (∃ t, codingDist p.1 u t < codingDist p.1 u c + codingDist p.1 c t ∧ p.2 t < x) →
      Tendsto (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real {t : I |
        codingDist p.1 u t < codingDist p.1 u c + codingDist p.1 c t ∧
        p.2 t ≤ x + ε ∧
        ∀ s, codingDist p.1 c s + codingDist p.1 s t = codingDist p.1 c t → x < p.2 s})
        (𝓝[>] 0) atTop := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (I)
  have : Countable D := hDc
  have h_above_ae : ∀ u : D, ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      AboveGood (rerootCode (u : I) p) := by
    intro u
    have hmap : μ.map (rerootCode (u : I)) = μ := hμ.map_rerootCode (u : I)
    have hmeas : Measurable (rerootCode (u : I)) :=
      (continuous_rerootCode.comp (continuous_const.prodMk continuous_id)).measurable
    have hae : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), AboveGood p :=
      IsScaledCodeLimit.ae_forall_tendsto_volume_above hμ
    have hmapm : Measure.map (rerootCode (u : I))
        (μ : Measure (C(I, ℝ) × C(I, ℝ))) = (μ : Measure (C(I, ℝ) × C(I, ℝ))) :=
      congrArg ProbabilityMeasure.toMeasure hmap
    rw [← hmapm] at hae
    exact MeasureTheory.ae_of_ae_map hmeas.aemeasurable hae
  have h_above_all : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ u : D, AboveGood (rerootCode (u : I) p) := by
    rw [ae_all_iff]
    exact h_above_ae
  filter_upwards [h_above_all, IsScaledCodeLimit.ae_apply_ends hμ,
      IsScaledCodeLimit.ae_forall_eq_of_codingDist_eq_zero hμ]
    with p habove hends hfib
  have he0 : p.1 0 = 0 := hends.2.1
  have he1 : p.1 1 = 0 := hends.2.2.1
  have hz0 : p.2 0 = 0 := hends.2.2.2.1
  have hz1 : p.2 1 = 0 := hends.2.2.2.2
  have hnonneg : ∀ s : I, 0 ≤ p.1 s := by
    intro s
    by_cases hs0 : s = 0
    · rw [hs0, he0]
    by_cases hs1 : s = 1
    · rw [hs1, he1]
    have hsIoo : s ∈ Set.Ioo (0 : I) 1 := by
      constructor
      · exact lt_of_le_of_ne s.2.1 (fun h => hs0 h.symm)
      · exact lt_of_le_of_ne s.2.2 (fun h => hs1 h)
    exact (hends.1 s hsIoo).le
  have hp_codeBase : p ∈ codeBase := ⟨hnonneg, he0, he1, hz0, hz1⟩
  intro c u x hcu hx ht₁
  obtain ⟨t₁, ht₁_ineq, ht₁_z⟩ := ht₁
  have hdct₁_pos : 0 < codingDist p.1 c t₁ := by
    have hnn := codingDist_nonneg p.1 c t₁
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro hzero
    have hzc : p.2 c = p.2 t₁ := hfib c t₁ hzero
    linarith
  obtain ⟨ρ, hρpos, hρ⟩ := exists_rho_label_gt (e := p.1) (z := p.2) hfib
    ⟨t₁, ht₁_z⟩ hx
  let δ : ℝ := min ρ (codingDist p.1 c t₁) / 2
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact half_pos (lt_min hρpos hdct₁_pos)
  have hδltρ : δ < ρ := by
    dsimp [δ]
    have hmin := min_le_left ρ (codingDist p.1 c t₁)
    linarith
  have hδlt : δ < codingDist p.1 c t₁ := by
    dsimp [δ]
    have hmin := min_le_right ρ (codingDist p.1 c t₁)
    linarith
  let c' : I := treeArc p.1 c t₁ δ
  have harc : IsTreeArc p.1 (treeArc p.1 c t₁) 0 (codingDist p.1 c t₁) :=
    isTreeArc_treeArc he0 hnonneg c t₁
  have hδmem : δ ∈ Set.Icc (0 : ℝ) (codingDist p.1 c t₁) := ⟨hδpos.le, hδlt.le⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (codingDist p.1 c t₁) :=
    ⟨le_rfl, hdct₁_pos.le⟩
  have hdcc' : codingDist p.1 c c' = δ := by
    have h0 : codingDist p.1 (treeArc p.1 c t₁ 0) (treeArc p.1 c t₁ δ) = δ := by
      have h := harc 0 h0mem δ hδmem
      rw [zero_sub, abs_neg, abs_of_nonneg hδpos.le] at h
      exact h
    have hzero : codingDist p.1 c (treeArc p.1 c t₁ 0) = 0 := by
      rw [codingDist_comm]
      exact codingDist_treeArc_zero c t₁
    have hcongr := codingDist_congr (e := p.1) (a := c) (a' := treeArc p.1 c t₁ 0)
      (b := c') (b' := treeArc p.1 c t₁ δ) hzero (codingDist_self p.1 c')
    exact hcongr.trans h0
  have hdc't₁ : codingDist p.1 c' t₁ = codingDist p.1 c t₁ - δ := by
    have hdist := harc δ hδmem (codingDist p.1 c t₁) ⟨hdct₁_pos.le, le_rfl⟩
    have hdist' : codingDist p.1 (treeArc p.1 c t₁ δ)
        (treeArc p.1 c t₁ (codingDist p.1 c t₁)) = codingDist p.1 c t₁ - δ := by
      rw [hdist, abs_of_nonpos (by linarith)]
      ring
    have ht1_zero : codingDist p.1 (treeArc p.1 c t₁ (codingDist p.1 c t₁)) t₁ = 0 :=
      codingDist_treeArc_codingDist he0 hnonneg c t₁
    have hcongr := codingDist_congr (e := p.1) (a := c') (a' := c')
      (b := t₁) (b' := treeArc p.1 c t₁ (codingDist p.1 c t₁))
      (codingDist_self p.1 c') (by rw [codingDist_comm]; exact ht1_zero)
    calc codingDist p.1 c' t₁
        = codingDist p.1 c' (treeArc p.1 c t₁ (codingDist p.1 c t₁)) := hcongr
      _ = codingDist p.1 (treeArc p.1 c t₁ δ)
            (treeArc p.1 c t₁ (codingDist p.1 c t₁)) := by
            rw [codingDist_comm, codingDist_comm]
      _ = codingDist p.1 c t₁ - δ := hdist'
  have hc'_between : codingDist p.1 c t₁ = codingDist p.1 c c' + codingDist p.1 c' t₁ := by
    rw [hdcc', hdc't₁]
    ring
  have hzc'_gt : x < p.2 c' := by
    apply hρ c'
    rw [hdcc']
    exact hδltρ
  have hopen : IsOpen {v : I | codingDist p.1 v c < codingDist p.1 c c'} := by
    have hcont : Continuous (fun v : I => codingDist p.1 v c) :=
      (continuous_codingDist p.1).comp (continuous_id.prodMk continuous_const)
    exact isOpen_lt hcont continuous_const
  have hne : {v : I | codingDist p.1 v c < codingDist p.1 c c'}.Nonempty := by
    refine ⟨c, ?_⟩
    change codingDist p.1 c c < codingDist p.1 c c'
    rw [codingDist_self, hdcc']
    exact hδpos
  obtain ⟨u₀, hu₀D, hu₀prop⟩ := hDd.exists_mem_open hopen hne
  have hdu₀c : codingDist p.1 u₀ c < codingDist p.1 c c' := hu₀prop
  have hc'_between_u₀ : codingDist p.1 u₀ t₁ = codingDist p.1 u₀ c' + codingDist p.1 c' t₁ :=
    between_of_between_of_dist_lt hc'_between hdu₀c
  let cs : I → I := circularShift u₀
  have hsurj := circularProjection_surjective p.1 u₀ hnonneg he0 he1
  obtain ⟨q, hq_proj⟩ := hsurj (projection p.1 t₁)
  have hcsq_t₁ : codingDist p.1 (cs q) t₁ = 0 := by
    have hproj : projection p.1 (cs q) = projection p.1 t₁ := by
      simpa only [cs, circularProjection_apply] using hq_proj
    exact (projection_eq_iff p.1 (cs q) t₁).1 hproj
  let p' : C(I, ℝ) × C(I, ℝ) := rerootCode u₀ p
  have hp'_fst : p'.1 = reroot p.1 u₀ hnonneg he0 he1 := by
    ext s
    change (rerootCode u₀ p).1 s = reroot p.1 u₀ hnonneg he0 he1 s
    rw [reroot_apply]
    exact rerootCode_fst_apply hp_codeBase u₀ s
  have hp'_dist : ∀ s t : I, codingDist p'.1 s t = codingDist p.1 (cs s) (cs t) := by
    intro s t
    rw [hp'_fst]
    exact codingDist_reroot p.1 u₀ hnonneg he0 he1 s t
  have hp'_0 : p'.1 0 = 0 := by
    rw [hp'_fst, reroot_apply]
    exact reroot_zero p.1 u₀ hnonneg he0 he1
  have hp'_nonneg : ∀ s : I, 0 ≤ p'.1 s := by
    intro s
    change 0 ≤ (rerootCode u₀ p).1 s
    rw [rerootCode_fst_apply hp_codeBase u₀ s]
    exact codingDist_nonneg p.1 u₀ (cs s)
  have hp'_fst_apply : ∀ s : I, p'.1 s = codingDist p.1 u₀ (cs s) := by
    intro s
    change (rerootCode u₀ p).1 s = codingDist p.1 u₀ (cs s)
    exact rerootCode_fst_apply hp_codeBase u₀ s
  have hp'_snd_apply : ∀ s : I, p'.2 s = p.2 (cs s) - p.2 u₀ := by
    intro s
    change (rerootCode u₀ p).2 s = p.2 (cs s) - p.2 u₀
    exact rerootCode_snd_apply hp_codeBase u₀ s
  let h : ℝ := codingDist p.1 u₀ c'
  have hh0 : 0 ≤ h := codingDist_nonneg p.1 u₀ c'
  have hp'_q : p'.1 q = codingDist p.1 u₀ t₁ := by
    rw [hp'_fst_apply q]
    exact codingDist_congr (e := p.1) (a := u₀) (a' := u₀) (b := cs q) (b' := t₁)
      (codingDist_self p.1 u₀) hcsq_t₁
  have hd_c't₁_pos : 0 < codingDist p.1 c' t₁ := by
    rw [hdc't₁]
    linarith
  have hh_lt_e'q : h < p'.1 q := by
    rw [hp'_q, hc'_between_u₀]
    have hh_eq : h = codingDist p.1 u₀ c' := rfl
    linarith
  let s' : I := ancestorTime p'.1 q h
  have hs'_anc : IsAncestorTime p'.1 s' q := by
    dsimp [s']
    exact isAncestorTime_ancestorTime hp'_0 q hh0
  have hs'_h : p'.1 s' = h := by
    dsimp [s']
    exact apply_ancestorTime hp'_0 hh0 (le_of_lt hh_lt_e'q)
  have h0s' : codingDist p'.1 0 s' = p'.1 s' :=
    codingDist_zero_left hp'_0 hp'_nonneg s'
  have hs'q : codingDist p'.1 s' q = p'.1 q - p'.1 s' :=
    codingDist_of_ancestorTime hs'_anc
  have h0q : codingDist p'.1 0 q = p'.1 q := codingDist_zero_left hp'_0 hp'_nonneg q
  have hs'_between0q : codingDist p'.1 0 s' + codingDist p'.1 s' q = codingDist p'.1 0 q := by
    rw [h0s', hs'q, h0q]
    ring
  obtain ⟨r, hr_proj⟩ := hsurj (projection p.1 c')
  have hcsr_c' : codingDist p.1 (cs r) c' = 0 := by
    have hproj : projection p.1 (cs r) = projection p.1 c' := by
      simpa only [cs, circularProjection_apply] using hr_proj
    exact (projection_eq_iff p.1 (cs r) c').1 hproj
  have hr_0r : codingDist p'.1 0 r = h := by
    rw [codingDist_zero_left hp'_0 hp'_nonneg r, hp'_fst_apply r]
    calc codingDist p.1 u₀ (cs r) = codingDist p.1 u₀ c' :=
          codingDist_congr (codingDist_self p.1 u₀) hcsr_c'
      _ = h := rfl
  have hr_rq : codingDist p'.1 r q = codingDist p.1 c' t₁ := by
    rw [hp'_dist r q]
    exact codingDist_congr hcsr_c' hcsq_t₁
  have hr_between0q : codingDist p'.1 0 r + codingDist p'.1 r q = codingDist p'.1 0 q := by
    rw [hr_0r, hr_rq, h0q, hp'_q, hc'_between_u₀]
  have hd'_s'r : codingDist p'.1 s' r = 0 :=
    codingDist_eq_zero_of_between_same_height hs'_between0q hr_between0q
      (h0s'.trans (hs'_h.trans hr_0r.symm))
  have hd_css'_csr : codingDist p.1 (cs s') (cs r) = 0 := by
    rw [← hp'_dist s' r]
    exact hd'_s'r
  have hd_css'_c' : codingDist p.1 (cs s') c' = 0 := by
    have htri := codingDist_triangle p.1 (cs s') (cs r) c'
    rw [hd_css'_csr, hcsr_c', zero_add] at htri
    exact le_antisymm htri (codingDist_nonneg p.1 (cs s') c')
  let x' : ℝ := x - p.2 u₀
  have hx'_lt : x' < p'.2 (ancestorTime p'.1 q h) := by
    have hz'_s' : p'.2 s' = p.2 c' - p.2 u₀ := by
      dsimp [s']
      rw [rerootCode_snd_apply hp_codeBase u₀]
      rw [hfib (cs s') c' hd_css'_c']
    rw [show ancestorTime p'.1 q h = s' from rfl, hz'_s']
    dsimp [x']
    linarith
  have hexists : ∃ t : I, h < intervalMin p'.1 q t ∧ p'.2 t < x' := by
    refine ⟨q, ?_, ?_⟩
    · rw [intervalMin_self]
      exact hh_lt_e'q
    · have hz'_q : p'.2 q = p.2 t₁ - p.2 u₀ := by
        rw [rerootCode_snd_apply hp_codeBase u₀ q]
        rw [hfib (cs q) t₁ hcsq_t₁]
      rw [hz'_q]
      dsimp [x']
      linarith
  let A' : ℝ → Set I := fun ε => {t : I |
    h < intervalMin p'.1 q t ∧
      p'.2 t ≤ x' + ε ∧
      ∀ s, IsAncestorTime p'.1 s t → h ≤ p'.1 s → x' < p'.2 s}
  have h_tendsto_A' : Tendsto (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real (A' ε))
      (𝓝[>] 0) atTop := by
    have h := habove ⟨u₀, hu₀D⟩ q h x' hh0 hh_lt_e'q hx'_lt hexists
    simpa only [A', p'] using h
  let V : ℝ → Set I := fun ε => {t : I |
    codingDist p.1 u t < codingDist p.1 u c + codingDist p.1 c t ∧
      p.2 t ≤ x + ε ∧
      ∀ s, codingDist p.1 c s + codingDist p.1 s t = codingDist p.1 c t → x < p.2 s}
  have hsub : ∀ ε : ℝ, A' ε ⊆ cs ⁻¹' V ε := by
    intro ε t ht
    change cs t ∈ V ε
    have hmt : h < intervalMin p'.1 q t := ht.1
    have hzt : p'.2 t ≤ x' + ε := ht.2.1
    have hzanc : ∀ s, IsAncestorTime p'.1 s t → h ≤ p'.1 s → x' < p'.2 s := ht.2.2
    have hq_t : codingDist p'.1 q t = codingDist p.1 t₁ (cs t) := by
      rw [hp'_dist q t]
      exact codingDist_congr hcsq_t₁ (codingDist_self p.1 (cs t))
    have hq_s' : codingDist p'.1 q s' = codingDist p.1 t₁ c' := by
      rw [hp'_dist q s']
      exact codingDist_congr hcsq_t₁ hd_css'_c'
    have hs'_t' : codingDist p'.1 s' t = codingDist p.1 c' (cs t) := by
      rw [hp'_dist s' t]
      exact codingDist_congr hd_css'_c' (codingDist_self p.1 (cs t))
    have hnot_c' : codingDist p.1 t₁ (cs t) < codingDist p.1 t₁ c' + codingDist p.1 c' (cs t) := by
      have hiff := (ancestorTime_intervalMin_lt_iff hp'_0 hp'_nonneg hs'_anc hs'_h).1 hmt
      rwa [hq_t, hq_s', hs'_t'] at hiff
    have hnot_c : codingDist p.1 t₁ (cs t) < codingDist p.1 t₁ c + codingDist p.1 c (cs t) :=
      not_between_of_between_of_not_between hc'_between hnot_c'
    have hnot_u : codingDist p.1 u (cs t) < codingDist p.1 u c + codingDist p.1 c (cs t) :=
      not_between_of_not_between_of_not_between ht₁_ineq hnot_c
    have hzt' : p.2 (cs t) ≤ x + ε := by
      have hz'_t : p'.2 t = p.2 (cs t) - p.2 u₀ := hp'_snd_apply t
      have hx'_eq : x' = x - p.2 u₀ := rfl
      linarith
    have hseg : ∀ s, codingDist p.1 c s + codingDist p.1 s (cs t) = codingDist p.1 c (cs t) →
        x < p.2 s := by
      intro s hs
      have hc'_cst : codingDist p.1 c (cs t) = codingDist p.1 c c' + codingDist p.1 c' (cs t) :=
        between_of_between_and_not_between hc'_between hnot_c'
      rcases between_dichotomy hc'_cst hs with hleft | hright
      · have hltρ : codingDist p.1 c s < ρ := by
          have hle : codingDist p.1 c s ≤ codingDist p.1 c c' := by
            have hnn := codingDist_nonneg p.1 s c'
            linarith
          rw [hdcc'] at hle
          exact lt_of_le_of_lt hle hδltρ
        exact hρ s hltρ
      · obtain ⟨r_s, hr_s_proj⟩ := hsurj (projection p.1 s)
        have hcsrs_s : codingDist p.1 (cs r_s) s = 0 := by
          have hproj : projection p.1 (cs r_s) = projection p.1 s := by
            simpa only [cs, circularProjection_apply] using hr_s_proj
          exact (projection_eq_iff p.1 (cs r_s) s).1 hproj
        have hright' : codingDist p'.1 s' r_s + codingDist p'.1 r_s t =
            codingDist p'.1 s' t := by
          rw [hp'_dist s' r_s, hp'_dist r_s t, hp'_dist s' t]
          rw [codingDist_congr hd_css'_c' hcsrs_s,
              codingDist_congr hcsrs_s (codingDist_self p.1 (cs t)),
              codingDist_congr hd_css'_c' (codingDist_self p.1 (cs t))]
          exact hright
        have hs'_t_anc : IsAncestorTime p'.1 s' t := by
          have heq_anc := ancestorTime_eq_of_lt (g := p'.1) (s := q) (t := t) hmt
          dsimp [s']
          rw [heq_anc]
          exact isAncestorTime_ancestorTime hp'_0 t hh0
        have h0t : codingDist p'.1 0 t = p'.1 t :=
          codingDist_zero_left hp'_0 hp'_nonneg t
        have hs't : codingDist p'.1 s' t = p'.1 t - p'.1 s' :=
          codingDist_of_ancestorTime hs'_t_anc
        have h0s't : codingDist p'.1 0 s' + codingDist p'.1 s' t = codingDist p'.1 0 t := by
          rw [h0s', hs't, h0t]
          ring
        obtain ⟨h0r_t, h0s'_r⟩ :=
          between_nested_right (e := p'.1) (a := 0) (b := s') (c := t) (r := r_s)
            h0s't hright'
        have h0s'_eq : codingDist p'.1 0 s' = h := by rw [h0s', hs'_h]
        have h_le_0r : h ≤ codingDist p'.1 0 r_s := by
          have h0r_eq : codingDist p'.1 0 r_s = h + codingDist p'.1 s' r_s := by
            rw [← h0s'_r, h0s'_eq]
          rw [h0r_eq]
          linarith [codingDist_nonneg p'.1 s' r_s]
        have h0r_le_t : codingDist p'.1 0 r_s ≤ p'.1 t := by
          have h0r_t' := h0r_t
          rw [h0t] at h0r_t'
          linarith [codingDist_nonneg p'.1 r_s t]
        let s_a : I := ancestorTime p'.1 t (codingDist p'.1 0 r_s)
        have hs_a_anc : IsAncestorTime p'.1 s_a t := by
          dsimp [s_a]
          exact isAncestorTime_ancestorTime hp'_0 t (codingDist_nonneg p'.1 0 r_s)
        have hs_a_g : p'.1 s_a = codingDist p'.1 0 r_s := by
          dsimp [s_a]
          exact apply_ancestorTime hp'_0 (codingDist_nonneg p'.1 0 r_s) h0r_le_t
        have h_le_s_a : h ≤ p'.1 s_a := by
          rw [hs_a_g]
          exact h_le_0r
        have h0s_a : codingDist p'.1 0 s_a = p'.1 s_a :=
          codingDist_zero_left hp'_0 hp'_nonneg s_a
        have hs_a_t : codingDist p'.1 s_a t = p'.1 t - p'.1 s_a :=
          codingDist_of_ancestorTime hs_a_anc
        have hs_a_between : codingDist p'.1 0 s_a + codingDist p'.1 s_a t =
            codingDist p'.1 0 t := by
          rw [h0s_a, hs_a_t, h0t]
          ring
        have h0_eq_height : codingDist p'.1 0 s_a = codingDist p'.1 0 r_s := by
          rw [h0s_a, hs_a_g]
        have hd'_s_a_r : codingDist p'.1 s_a r_s = 0 :=
          codingDist_eq_zero_of_between_same_height hs_a_between h0r_t h0_eq_height
        have hd'_s_a_csr : codingDist p.1 (cs s_a) (cs r_s) = 0 := by
          rw [← hp'_dist s_a r_s]
          exact hd'_s_a_r
        have hd_css_a_s : codingDist p.1 (cs s_a) s = 0 := by
          have htri := codingDist_triangle p.1 (cs s_a) (cs r_s) s
          rw [hd'_s_a_csr, hcsrs_s, zero_add] at htri
          exact le_antisymm htri (codingDist_nonneg p.1 (cs s_a) s)
        have hz'_s_a : p'.2 s_a = p.2 (cs s_a) - p.2 u₀ := hp'_snd_apply s_a
        have hz_eq : p.2 (cs s_a) = p.2 s := hfib (cs s_a) s hd_css_a_s
        have hlt' : x' < p'.2 s_a := hzanc s_a hs_a_anc h_le_s_a
        dsimp [x'] at hlt'
        linarith
    exact ⟨hnot_u, hzt', hseg⟩
  have hmeasure : ∀ ε : ℝ, volume.real (A' ε) ≤ volume.real (V ε) := by
    intro ε
    have h1 : volume.real (A' ε) ≤ volume.real (cs ⁻¹' V ε) :=
      measureReal_mono (hsub ε) (measure_ne_top volume _)
    have h2 : volume.real (cs ⁻¹' V ε) ≤ volume.real (V ε) := by
      have hpre := (measurePreserving_circularShift u₀).measure_preimage_le (V ε)
      have htop : (volume : Measure I) (V ε) ≠ ⊤ := measure_ne_top volume _
      rw [Measure.real, Measure.real]
      exact ENNReal.toReal_mono htop hpre
    exact h1.trans h2
  have hmono : (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real (A' ε)) ≤ᶠ[𝓝[>] 0]
      (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real (V ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    exact mul_le_mul_of_nonneg_left (hmeasure ε) (Real.rpow_nonneg hεpos.le _)
  have hfinal := tendsto_atTop_mono' _ hmono h_tendsto_A'
  simpa only [V] using hfinal

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.PositiveCode

/-!
# Minimal geodesics in a positive code

We define the minimal radial geodesic to a time `s`, prove that it is a radial geodesic,
strictly increasing and left-continuous, and give a criterion for left simplicity.
-/

@[expose] public section

open Set Filter Topology
open scoped unitInterval
open BGW.ContinuumTrees.Coding

namespace BrownianMap

/-- The **minimal geodesic** to `s`: at each time, the infimum of the radial geodesics to `s`
that stay before `s`. -/
noncomputable def minimalTime (z : C(I, ℝ)) (D : I → I → ℝ) (s : I) (t : ℝ) : I :=
  sInf {a | ∃ ω, IsRadialGeodesic z D s ω ∧ (∀ r ∈ Icc 0 (z s), ω r ≤ s) ∧ ω t = a}

/-- The time `s` is **left simple** if every radial geodesic to `s` that stays before `s` is at
`D`-distance zero from the simple geodesic to `s`, at every label in `[0, z s]`. -/
def IsLeftSimple (z : C(I, ℝ)) (D : I → I → ℝ) (s : I) : Prop :=
  ∀ ω, IsRadialGeodesic z D s ω → (∀ r ∈ Icc 0 (z s), ω r ≤ s) →
    ∀ t ∈ Icc 0 (z s), D (ω t) (ancestorTime z s t) = 0

private def GoodRadial (z : C(I, ℝ)) (D : I → I → ℝ) (s : I) (ω : ℝ → I) : Prop :=
  IsRadialGeodesic z D s ω ∧ ∀ r ∈ Icc 0 (z s), ω r ≤ s

private def minimalSet (z : C(I, ℝ)) (D : I → I → ℝ) (s : I) (t : ℝ) : Set I :=
  {a | ∃ ω, IsRadialGeodesic z D s ω ∧ (∀ r ∈ Icc 0 (z s), ω r ≤ s) ∧ ω t = a}

private lemma minimalTime_eq_sInf (z : C(I, ℝ)) (D : I → I → ℝ) (s : I) (t : ℝ) :
    minimalTime z D s t = sInf (minimalSet z D s t) := rfl

private lemma D_nonneg {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D)
    (s t : I) : 0 ≤ D s t := by
  have h1 := h.triangle s t s
  rw [h.self s, h.symm t s] at h1
  linarith

private lemma goodRadial_ancestorTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s : I) : GoodRadial z D s (ancestorTime z s) := by
  refine ⟨h.isRadialGeodesic_ancestorTime s, ?_⟩
  intro r _
  exact ancestorTime_le z s r

private lemma minimalSet_nonempty {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s : I) (t : ℝ) : (minimalSet z D s t).Nonempty := by
  refine ⟨ancestorTime z s t, ?_⟩
  exact ⟨ancestorTime z s, (goodRadial_ancestorTime h s).1,
    (goodRadial_ancestorTime h s).2, rfl⟩

private lemma minimalTime_le_value {z : C(I, ℝ)} {D : I → I → ℝ} {s : I} {ω : ℝ → I}
    (hω : GoodRadial z D s ω) (t : ℝ) : minimalTime z D s t ≤ ω t := by
  rw [minimalTime_eq_sInf]
  exact sInf_le ⟨ω, hω.1, hω.2, rfl⟩

/-- The minimal geodesic is before every radial geodesic to `s` that stays before `s`. -/
theorem IsRadialGeodesic.minimalTime_le {z : C(I, ℝ)} {D : I → I → ℝ} {s : I}
    {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω)
    (hs : ∀ r ∈ Icc 0 (z s), ω r ≤ s) (t : ℝ) : minimalTime z D s t ≤ ω t :=
  minimalTime_le_value ⟨hω, hs⟩ t

/-- The minimal geodesic to `s` stays before `s`. -/
theorem IsPositiveCode.minimalTime_le {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {t : ℝ} (ht : t ∈ Icc 0 (z s)) :
    minimalTime z D s t ≤ s := by
  have _ := ht
  have hval := minimalTime_le_value (goodRadial_ancestorTime h s) t
  exact le_trans hval (ancestorTime_le z s t)

/-- The least representative in the `D`-class of a time. -/
private noncomputable def leastTime (D : I → I → ℝ) (x : I) : I :=
  sInf {a : I | D a x = 0}

private lemma leastTime_le {D : I → I → ℝ} {x a : I} (h : D a x = 0) :
    leastTime D x ≤ a := by
  exact sInf_le h

private lemma D_leastTime_self {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (x : I) : D (leastTime D x) x = 0 := by
  let K : Set I := {a | D a x = 0}
  have hc : IsClosed K := by
    have hpre := h.isClosed_eq_zero.preimage
      (continuous_id.prodMk (continuous_const : Continuous fun _ : I => x))
    simpa [K, Set.preimage_ofPred_eq] using hpre
  have hne : K.Nonempty := ⟨x, h.self x⟩
  have hbdd : BddBelow K := ⟨0, fun a _ => bot_le⟩
  have hmem : leastTime D x ∈ K := hc.csInf_mem hne hbdd
  exact hmem

private lemma D_leastTime_symm {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (x : I) : D x (leastTime D x) = 0 := by
  rw [h.symm]
  exact D_leastTime_self h x

private lemma leastTime_eq_of_Dzero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {x y : I} (hxy : D x y = 0) :
    leastTime D x = leastTime D y := by
  have hyx : D y x = 0 := by rwa [h.symm] at hxy
  apply le_antisymm
  · apply leastTime_le
    have h1 := h.triangle (leastTime D y) y x
    rw [D_leastTime_self h y, hyx, add_zero] at h1
    exact le_antisymm h1 (D_nonneg h (leastTime D y) x)
  · apply leastTime_le
    have h1 := h.triangle (leastTime D x) x y
    rw [D_leastTime_self h x, hxy, add_zero] at h1
    exact le_antisymm h1 (D_nonneg h (leastTime D x) y)

private lemma label_leastTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (x : I) : z (leastTime D x) = z x := by
  have hD := D_leastTime_self h x
  have habs := h.abs_sub_le (leastTime D x) x
  rw [hD] at habs
  have h0 : |z (leastTime D x) - z x| = 0 := le_antisymm habs (abs_nonneg _)
  have hsub := abs_eq_zero.mp h0
  linarith

private noncomputable def normalize (D : I → I → ℝ) (ω : ℝ → I) : ℝ → I :=
  fun t => leastTime D (ω t)

private lemma D_normalize {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (ω : ℝ → I) (r t : ℝ) :
    D (normalize D ω r) (normalize D ω t) = D (ω r) (ω t) := by
  change D (leastTime D (ω r)) (leastTime D (ω t)) = D (ω r) (ω t)
  apply le_antisymm
  · have h1 := h.triangle (leastTime D (ω r)) (ω r) (leastTime D (ω t))
    have h2 := h.triangle (ω r) (ω t) (leastTime D (ω t))
    have hz1 := D_leastTime_self h (ω r)
    have hz2 := D_leastTime_symm h (ω t)
    rw [hz1, zero_add] at h1
    rw [hz2, add_zero] at h2
    exact le_trans h1 h2
  · have h1 := h.triangle (ω r) (leastTime D (ω r)) (ω t)
    have h2 := h.triangle (leastTime D (ω r)) (leastTime D (ω t)) (ω t)
    have hz1 := D_leastTime_symm h (ω r)
    have hz2 := D_leastTime_self h (ω t)
    rw [hz1, zero_add] at h1
    rw [hz2, add_zero] at h2
    exact le_trans h1 h2

private lemma normalize_fixed {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (x : I) :
    leastTime D (leastTime D x) = leastTime D x :=
  leastTime_eq_of_Dzero h (D_leastTime_self h x)

private lemma normalize_normalized {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (ω : ℝ → I) (t : ℝ) :
    normalize D ω t = leastTime D (normalize D ω t) := by
  rw [normalize, normalize_fixed h]

private lemma GoodRadial.normalize {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I} (hω : GoodRadial z D s ω) :
    GoodRadial z D s (normalize D ω) ∧
      ∀ t, normalize D ω t = leastTime D (normalize D ω t) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · change D 0 (leastTime D (ω 0)) = 0
    have h1 := h.triangle 0 (ω 0) (leastTime D (ω 0))
    rw [hω.1.1, D_leastTime_symm h (ω 0), zero_add] at h1
    exact le_antisymm h1 (D_nonneg h 0 (leastTime D (ω 0)))
  · change D (leastTime D (ω (z s))) s = 0
    have h1 := h.triangle (leastTime D (ω (z s))) (ω (z s)) s
    rw [D_leastTime_self h (ω (z s)), hω.1.2.1, zero_add] at h1
    exact le_antisymm h1 (D_nonneg h (leastTime D (ω (z s))) s)
  · intro r hr t ht
    simpa [normalize] using D_normalize h ω r t ▸ hω.1.2.2 r hr t ht
  · intro r hr
    change leastTime D (ω r) ≤ s
    exact le_trans (leastTime_le (h.self (ω r))) (hω.2 r hr)
  · intro t
    exact normalize_normalized h ω t

private lemma codingDist_eq_zero_iff {e : C(I, ℝ)} {s t : I} :
    codingDist e s t = 0 ↔ e s = intervalMin e s t ∧ e t = intervalMin e s t := by
  have h1 := intervalMin_le_left e s t
  have h2 := intervalMin_le_right e s t
  dsimp only [codingDist]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h1', h2'⟩
    linarith

private lemma normalized_zero_eq {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω ω' : ℝ → I}
    (hω : GoodRadial z D s ω) (hω' : GoodRadial z D s ω')
    (hn : ∀ t, ω t = leastTime D (ω t)) (hn' : ∀ t, ω' t = leastTime D (ω' t)) :
    ω 0 = ω' 0 := by
  have hD : D (ω 0) (ω' 0) = 0 := by
    have h1 := h.triangle (ω 0) 0 (ω' 0)
    rw [h.symm (ω 0) 0, hω.1.1, hω'.1.1, zero_add] at h1
    exact le_antisymm h1 (D_nonneg h (ω 0) (ω' 0))
  have hc := leastTime_eq_of_Dzero h hD
  rw [← hn 0, ← hn' 0] at hc
  exact hc

private lemma normalized_end_eq {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω ω' : ℝ → I}
    (hω : GoodRadial z D s ω) (hω' : GoodRadial z D s ω')
    (hn : ∀ t, ω t = leastTime D (ω t)) (hn' : ∀ t, ω' t = leastTime D (ω' t)) :
    ω (z s) = ω' (z s) := by
  have hD : D (ω (z s)) (ω' (z s)) = 0 := by
    have h1 := h.triangle (ω (z s)) s (ω' (z s))
    rw [hω.1.2.1, h.symm s (ω' (z s)), hω'.1.2.1, add_zero] at h1
    exact le_antisymm h1 (D_nonneg h (ω (z s)) (ω' (z s)))
  have hc := leastTime_eq_of_Dzero h hD
  rw [← hn (z s), ← hn' (z s)] at hc
  exact hc

private lemma normalized_lt_eventually {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω ω' : ℝ → I}
    (hω : GoodRadial z D s ω) (hω' : GoodRadial z D s ω')
    (hn : ∀ t, ω t = leastTime D (ω t)) (hn' : ∀ t, ω' t = leastTime D (ω' t))
    {q : ℝ} (hq0 : 0 < q) (hqs : q < z s) (hlt : ω q < ω' q) :
    ∀ᶠ r in 𝓝 q, ω r < ω' r := by
  by_contra hnot
  have hfreq : ∃ᶠ r in 𝓝 q, ¬ ω r < ω' r := Filter.not_eventually.mp hnot
  obtain ⟨r, hr_tend, hr_notlt⟩ := Filter.frequently_iff_seq_forall.mp hfreq
  have hr_ge : ∀ k, ω' (r k) ≤ ω (r k) := fun k => le_of_not_gt (hr_notlt k)
  have hq_mem : q ∈ Ioo (0 : ℝ) (z s) := ⟨hq0, hqs⟩
  have hev : ∀ᶠ k in atTop, r k ∈ Ioo (0 : ℝ) (z s) :=
    hr_tend.eventually (isOpen_Ioo.mem_nhds hq_mem)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let u : ℕ → ℝ := fun k => r (k + N)
  have hu_tend : Tendsto u atTop (𝓝 q) :=
    (Filter.tendsto_add_atTop_iff_nat N).mpr hr_tend
  have hu_mem : ∀ k, u k ∈ Ioo (0 : ℝ) (z s) := fun k => hN (k + N) (Nat.le_add_left N k)
  have hu_ge : ∀ k, ω' (u k) ≤ ω (u k) := fun k => hr_ge (k + N)
  let pair : ℕ → I × I := fun k => (ω (u k), ω' (u k))
  obtain ⟨⟨x, x'⟩, -, φ, hφ, hp_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := pair) (fun k => Set.mem_univ (pair k))
  have hω_tend : Tendsto (fun k => ω (u (φ k))) atTop (𝓝 x) :=
    (continuous_fst.tendsto (x, x')).comp hp_tend
  have hω'_tend : Tendsto (fun k => ω' (u (φ k))) atTop (𝓝 x') :=
    (continuous_snd.tendsto (x, x')).comp hp_tend
  have huφ_tend : Tendsto (fun k => u (φ k)) atTop (𝓝 q) :=
    hu_tend.comp hφ.tendsto_atTop
  have hx'x : x' ≤ x := by
    have hclosed := isClosed_le
      (continuous_snd : Continuous fun p : I × I => p.2)
      (continuous_fst : Continuous fun p : I × I => p.1)
    exact hclosed.mem_of_tendsto hp_tend
      (Eventually.of_forall fun k => hu_ge (φ k))
  have hq_mem' : q ∈ Icc (0 : ℝ) (z s) := ⟨hq0.le, hqs.le⟩
  have hD_x : D x (ω q) = 0 := by
    have hdist : Tendsto (fun k => D (ω (u (φ k))) (ω q)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => |q - u (φ k)|) atTop (𝓝 0) := by
        have hc : Continuous (fun r : ℝ => |q - r|) := by fun_prop
        have hc0 : Tendsto (fun r : ℝ => |q - r|) (𝓝 q) (𝓝 0) := by
          simpa using (hc.tendsto q)
        exact hc0.comp huφ_tend
      refine Tendsto.congr' ?_ h1
      filter_upwards with k
      have hk : u (φ k) ∈ Icc (0 : ℝ) (z s) :=
        ⟨(hu_mem (φ k)).1.le, (hu_mem (φ k)).2.le⟩
      exact (hω.1.2.2 (u (φ k)) hk q hq_mem').symm
    have hcont : Continuous fun a : I => D a (ω q) :=
      h.continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : I => ω q))
    have hlim : Tendsto (fun k => D (ω (u (φ k))) (ω q)) atTop (𝓝 (D x (ω q))) :=
      (hcont.tendsto x).comp hω_tend
    exact tendsto_nhds_unique hlim hdist
  have hD_x' : D x' (ω' q) = 0 := by
    have hdist : Tendsto (fun k => D (ω' (u (φ k))) (ω' q)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => |q - u (φ k)|) atTop (𝓝 0) := by
        have hc : Continuous (fun r : ℝ => |q - r|) := by fun_prop
        have hc0 : Tendsto (fun r : ℝ => |q - r|) (𝓝 q) (𝓝 0) := by
          simpa using (hc.tendsto q)
        exact hc0.comp huφ_tend
      refine Tendsto.congr' ?_ h1
      filter_upwards with k
      have hk : u (φ k) ∈ Icc (0 : ℝ) (z s) :=
        ⟨(hu_mem (φ k)).1.le, (hu_mem (φ k)).2.le⟩
      exact (hω'.1.2.2 (u (φ k)) hk q hq_mem').symm
    have hcont : Continuous fun a : I => D a (ω' q) :=
      h.continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : I => ω' q))
    have hlim : Tendsto (fun k => D (ω' (u (φ k))) (ω' q)) atTop (𝓝 (D x' (ω' q))) :=
      (hcont.tendsto x').comp hω'_tend
    exact tendsto_nhds_unique hlim hdist
  have hx_le_s : x ≤ s := by
    exact le_of_tendsto hω_tend (Eventually.of_forall fun k => by
      exact hω.2 (u (φ k)) ⟨(hu_mem (φ k)).1.le, (hu_mem (φ k)).2.le⟩)
  have hx'_le_s : x' ≤ s := by
    exact le_of_tendsto hω'_tend (Eventually.of_forall fun k => by
      exact hω'.2 (u (φ k)) ⟨(hu_mem (φ k)).1.le, (hu_mem (φ k)).2.le⟩)
  have hωq_le_x : ω q ≤ x := by
    rw [hn q]
    exact leastTime_le hD_x
  have hω'q_le_x' : ω' q ≤ x' := by
    rw [hn' q]
    exact leastTime_le hD_x'
  have hωq_label : z (ω q) = q := hω.1.label_eq h hq_mem'
  have hω'q_label : z (ω' q) = q := hω'.1.label_eq h hq_mem'
  have hD_symm : D (ω q) x = 0 := by rwa [h.symm] at hD_x
  have hclasses_eq : D (ω q) (ω' q) = 0 → ω q = ω' q := by
    intro hab
    have hc := leastTime_eq_of_Dzero h hab
    rw [← hn q, ← hn' q] at hc
    exact hc
  rcases (h.eq_zero_iff (ω q) x).1 hD_symm with hcd | happrox
  · have hle : q ≤ z (ω q) := by rw [hωq_label]
    have hD' : D (ω' q) (ω q) = 0 := by
      have hres := IsRadialGeodesic.le_label h hω'.1 (a := ω q) (b := x)
        hωq_le_x hcd (t₁ := q) (t₂ := z s) hq0.le hqs le_rfl
        (x := ω' q) (y := s) ⟨hlt.le, le_trans hω'q_le_x' hx'x⟩
        (by rintro ⟨-, hsx⟩; exact (not_lt_of_ge hx_le_s) hsx)
        (Or.inl ⟨h.self (ω' q), hω'.1.2.1⟩)
      exact hres.2 (by rw [hωq_label])
    have hD'' : D (ω q) (ω' q) = 0 := by rwa [h.symm] at hD'
    exact (ne_of_lt hlt) (hclasses_eq hD'')
  · have hz_eq : z x = q := by
      have hzx : z x = z (ω q) := by
        have habs := h.abs_sub_le x (ω q)
        rw [hD_x] at habs
        have h0 : |z x - z (ω q)| = 0 := le_antisymm habs (abs_nonneg _)
        linarith [abs_eq_zero.mp h0]
      rw [hzx, hωq_label]
    have hmin : q ≤ intervalMin z (ω q) (ω' q) := by
      apply le_intervalMin
      intro a ha
      have ha' : ω q ≤ a ∧ a ≤ ω' q := by
        rwa [Set.uIcc_of_le hlt.le] at ha
      have hamem : a ∈ Set.uIcc (ω q) x := by
        rw [Set.uIcc_of_le hωq_le_x]
        exact ⟨ha'.1, le_trans ha'.2 (le_trans hω'q_le_x' hx'x)⟩
      have hint : intervalMin z (ω q) x = q := by
        rw [← happrox.2, hωq_label]
      rw [← hint]
      exact intervalMin_le z (ω q) x hamem
    have hmin_eq : intervalMin z (ω q) (ω' q) = q := by
      apply le_antisymm
      · exact le_trans (intervalMin_le_left z (ω q) (ω' q)) (le_of_eq hωq_label)
      · exact hmin
    have hD' : D (ω q) (ω' q) = 0 := by
      rw [h.eq_zero_iff]
      right
      exact ⟨hωq_label.trans hω'q_label.symm, hωq_label.trans hmin_eq.symm⟩
    exact (ne_of_lt hlt) (hclasses_eq hD')

private lemma strict_mem_Ioo_of_normalized {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω ω' : ℝ → I}
    (hω : GoodRadial z D s ω) (hω' : GoodRadial z D s ω')
    (hn : ∀ t, ω t = leastTime D (ω t)) (hn' : ∀ t, ω' t = leastTime D (ω' t))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (z s)) (hlt : ω u < ω' u) :
    u ∈ Ioo (0 : ℝ) (z s) := by
  refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
  · intro h0
    rw [← h0, normalized_zero_eq h hω hω' hn hn'] at hlt
    exact (lt_irrefl _) hlt
  · intro h1
    rw [h1, normalized_end_eq h hω hω' hn hn'] at hlt
    exact (lt_irrefl _) hlt

private lemma exists_eq_of_strict_cross {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω ω' : ℝ → I}
    (hω : GoodRadial z D s ω) (hω' : GoodRadial z D s ω')
    (hn : ∀ t, ω t = leastTime D (ω t)) (hn' : ∀ t, ω' t = leastTime D (ω' t))
    {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) (z s)) (ht : t ∈ Icc (0 : ℝ) (z s))
    (hrt : r ≤ t) (hrlt : ω r < ω' r) (htlt : ω' t < ω t) :
    ∃ u ∈ Icc r t, ω u = ω' u := by
  by_contra hnone
  let U : Set ℝ := Ioo (0 : ℝ) (z s) ∩ {u | ω u < ω' u}
  let V : Set ℝ := Ioo (0 : ℝ) (z s) ∩ {u | ω' u < ω u}
  have hUopen : IsOpen U := by
    change IsOpen (Ioo (0 : ℝ) (z s) ∩ {u | ω u < ω' u})
    rw [isOpen_iff_mem_nhds]
    intro u hu
    exact Filter.inter_mem (isOpen_Ioo.mem_nhds hu.1)
      (normalized_lt_eventually h hω hω' hn hn' hu.1.1 hu.1.2 hu.2)
  have hVopen : IsOpen V := by
    change IsOpen (Ioo (0 : ℝ) (z s) ∩ {u | ω' u < ω u})
    rw [isOpen_iff_mem_nhds]
    intro u hu
    exact Filter.inter_mem (isOpen_Ioo.mem_nhds hu.1)
      (normalized_lt_eventually h hω' hω hn' hn hu.1.1 hu.1.2 hu.2)
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro u hu hv
    have hu' : ω u < ω' u := by simpa [U] using hu.2
    have hv' : ω' u < ω u := by simpa [V] using hv.2
    exact lt_asymm hu' hv'
  have hcover : Icc r t ⊆ U ∪ V := by
    intro u hu
    have hne : ω u ≠ ω' u := by
      intro heq
      exact hnone ⟨u, hu, heq⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      change u ∈ Ioo (0 : ℝ) (z s) ∩ {u | ω u < ω' u}
      refine ⟨strict_mem_Ioo_of_normalized h hω hω' hn hn' ⟨?_, ?_⟩ hlt, hlt⟩
      · exact le_trans hr.1 hu.1
      · exact le_trans hu.2 ht.2
    · right
      change u ∈ Ioo (0 : ℝ) (z s) ∩ {u | ω' u < ω u}
      refine ⟨strict_mem_Ioo_of_normalized h hω' hω hn' hn ⟨?_, ?_⟩ hgt, hgt⟩
      · exact le_trans hr.1 hu.1
      · exact le_trans hu.2 ht.2
  have hrU : r ∈ U := by
    change r ∈ Ioo (0 : ℝ) (z s) ∩ {u | ω u < ω' u}
    exact ⟨strict_mem_Ioo_of_normalized h hω hω' hn hn' hr hrlt, hrlt⟩
  have htV : t ∈ V := by
    change t ∈ Ioo (0 : ℝ) (z s) ∩ {u | ω' u < ω u}
    exact ⟨strict_mem_Ioo_of_normalized h hω' hω hn' hn ht htlt, htlt⟩
  have hsub : Icc r t ⊆ U :=
    (isPreconnected_Icc (a := r) (b := t)).subset_left_of_subset_union hUopen hVopen hdisj hcover
      ⟨r, ⟨le_rfl, hrt⟩, hrU⟩
  exact Set.disjoint_left.mp hdisj (hsub ⟨hrt, le_rfl⟩) htV

private noncomputable def meetPath (ω ω' : ℝ → I) : ℝ → I :=
  fun t => min (ω t) (ω' t)

private lemma label_meet {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω ω' : ℝ → I}
    (hω : GoodRadial z D s ω) (hω' : GoodRadial z D s ω')
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (z s)) : z (meetPath ω ω' u) = u := by
  by_cases hle : ω u ≤ ω' u
  · rw [meetPath, min_eq_left hle]
    exact hω.1.label_eq h hu
  · have hge : ω' u ≤ ω u := le_of_not_ge hle
    rw [meetPath, min_eq_right hge]
    exact hω'.1.label_eq h hu

private lemma meet_dist_le_one {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω ω' : ℝ → I}
    (hω : GoodRadial z D s ω) (hω' : GoodRadial z D s ω')
    (hn : ∀ t, ω t = leastTime D (ω t)) (hn' : ∀ t, ω' t = leastTime D (ω' t))
    {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) (z s)) (ht : t ∈ Icc (0 : ℝ) (z s))
    (hrt : r ≤ t) :
    D (meetPath ω ω' r) (meetPath ω ω' t) = t - r := by
  have hlower : t - r ≤ D (meetPath ω ω' r) (meetPath ω ω' t) := by
    have habs := h.abs_sub_le (meetPath ω ω' r) (meetPath ω ω' t)
    rw [label_meet h hω hω' hr, label_meet h hω hω' ht] at habs
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrt)] at habs
  apply le_antisymm ?_ hlower
  have hdist_ω_r := hω.1.2.2 r hr t ht
  have hdist_ω'_r := hω'.1.2.2 r hr t ht
  rw [abs_of_nonneg (sub_nonneg.mpr hrt)] at hdist_ω_r hdist_ω'_r
  by_cases h1 : ω r ≤ ω' r
  · have hmr : meetPath ω ω' r = ω r := min_eq_left h1
    by_cases h2 : ω t ≤ ω' t
    · have hmt : meetPath ω ω' t = ω t := min_eq_left h2
      rw [hmr, hmt]
      exact hdist_ω_r.le
    · have h2' : ω' t ≤ ω t := le_of_not_ge h2
      have hmt : meetPath ω ω' t = ω' t := min_eq_right h2'
      by_cases heq : ω r = ω' r
      · rw [hmr, hmt, heq]
        exact hdist_ω'_r.le
      · have hlt_r : ω r < ω' r := lt_of_le_of_ne h1 heq
        have hlt_t : ω' t < ω t := lt_of_le_of_ne h2' (fun h' => h2 (le_of_eq h'.symm))
        obtain ⟨x, hx, hx_eq⟩ := exists_eq_of_strict_cross h hω hω' hn hn' hr ht hrt hlt_r hlt_t
        have hxr : r ≤ x := hx.1
        have hxt : x ≤ t := hx.2
        have hxr_mem : x ∈ Icc (0 : ℝ) (z s) := ⟨le_trans hr.1 hxr, le_trans hxt ht.2⟩
        have hdr : D (ω r) (ω x) = x - r := by
          have hd := hω.1.2.2 r hr x hxr_mem
          rwa [abs_of_nonneg (sub_nonneg.mpr hxr)] at hd
        have hdt : D (ω x) (ω' t) = t - x := by
          have hd := hω'.1.2.2 x hxr_mem t ht
          rw [← hx_eq] at hd
          rwa [abs_of_nonneg (sub_nonneg.mpr hxt)] at hd
        calc
          D (meetPath ω ω' r) (meetPath ω ω' t) = D (ω r) (ω' t) := by rw [hmr, hmt]
          _ ≤ D (ω r) (ω x) + D (ω x) (ω' t) := h.triangle _ _ _
          _ = t - r := by rw [hdr, hdt]; ring
  · have h1' : ω' r ≤ ω r := le_of_not_ge h1
    have hmr : meetPath ω ω' r = ω' r := min_eq_right h1'
    by_cases h2 : ω t ≤ ω' t
    · have hmt : meetPath ω ω' t = ω t := min_eq_left h2
      by_cases heq : ω t = ω' t
      · rw [hmr, hmt, heq]
        exact hdist_ω'_r.le
      · have hlt_r : ω' r < ω r := lt_of_le_of_ne h1' (fun h' => h1 (le_of_eq h'.symm))
        have hlt_t : ω t < ω' t := lt_of_le_of_ne h2 heq
        obtain ⟨x, hx, hx_eq⟩ :=
          exists_eq_of_strict_cross h hω' hω hn' hn hr ht hrt hlt_r hlt_t
        have hxr : r ≤ x := hx.1
        have hxt : x ≤ t := hx.2
        have hxr_mem : x ∈ Icc (0 : ℝ) (z s) := ⟨le_trans hr.1 hxr, le_trans hxt ht.2⟩
        have hdr : D (ω' r) (ω' x) = x - r := by
          have hd := hω'.1.2.2 r hr x hxr_mem
          rwa [abs_of_nonneg (sub_nonneg.mpr hxr)] at hd
        have hdt : D (ω' x) (ω t) = t - x := by
          have hd := hω.1.2.2 x hxr_mem t ht
          rw [← hx_eq] at hd
          rwa [abs_of_nonneg (sub_nonneg.mpr hxt)] at hd
        calc
          D (meetPath ω ω' r) (meetPath ω ω' t) = D (ω' r) (ω t) := by rw [hmr, hmt]
          _ ≤ D (ω' r) (ω' x) + D (ω' x) (ω t) := h.triangle _ _ _
          _ = t - r := by rw [hdr, hdt]; ring
    · have h2' : ω' t ≤ ω t := le_of_not_ge h2
      have hmt : meetPath ω ω' t = ω' t := min_eq_right h2'
      rw [hmr, hmt]
      exact hdist_ω'_r.le

private lemma GoodRadial.meet {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω ω' : ℝ → I}
    (hω : GoodRadial z D s ω) (hω' : GoodRadial z D s ω')
    (hn : ∀ t, ω t = leastTime D (ω t)) (hn' : ∀ t, ω' t = leastTime D (ω' t)) :
    GoodRadial z D s (meetPath ω ω') ∧ ∀ t, meetPath ω ω' t = leastTime D (meetPath ω ω' t) := by
  have hzero : ω 0 = ω' 0 := normalized_zero_eq h hω hω' hn hn'
  have hend : ω (z s) = ω' (z s) := normalized_end_eq h hω hω' hn hn'
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [meetPath, min_eq_left (le_of_eq hzero)]
    exact hω.1.1
  · rw [meetPath, min_eq_left (le_of_eq hend)]
    exact hω.1.2.1
  · intro r hr t ht
    rcases le_total r t with hrt | htr
    · rw [meet_dist_le_one h hω hω' hn hn' hr ht hrt,
        abs_of_nonneg (sub_nonneg.mpr hrt)]
    · have hdist := meet_dist_le_one h hω hω' hn hn' ht hr htr
      rw [abs_of_nonpos (sub_nonpos.mpr htr), h.symm]
      simpa using hdist
  · intro r hr
    exact le_trans (min_le_left _ _) (hω.2 r hr)
  · intro t
    by_cases hle : ω t ≤ ω' t
    · rw [meetPath, min_eq_left hle]
      exact hn t
    · have hge : ω' t ≤ ω t := le_of_not_ge hle
      rw [meetPath, min_eq_right hge]
      exact hn' t

private lemma continuous_D_left {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (a : I) : Continuous fun b : I => D a b :=
  h.continuous.comp (continuous_const.prodMk continuous_id)

private lemma continuous_D_right {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (b : I) : Continuous fun a : I => D a b :=
  h.continuous.comp (continuous_id.prodMk continuous_const)

private lemma exists_normalized_value_lt_add {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s : I) (u : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ω, GoodRadial z D s ω ∧ (∀ t, ω t = leastTime D (ω t)) ∧
      minimalTime z D s u ≤ ω u ∧ (ω u : ℝ) < (minimalTime z D s u : ℝ) + η := by
  let μ := minimalTime z D s u
  by_cases hμ1 : μ < (1 : I)
  · have hμlt1 : (μ : ℝ) < 1 := hμ1
    let bval : ℝ := min 1 ((μ : ℝ) + η / 2)
    have hb0 : 0 ≤ bval := le_trans μ.2.1 (le_min hμ1.le (by linarith))
    have hb1 : bval ≤ 1 := min_le_left _ _
    have hb_gt : (μ : ℝ) < bval := lt_min hμlt1 (by linarith)
    let b : I := ⟨bval, hb0, hb1⟩
    have hμ_lt_b : μ < b := hb_gt
    have hsInf_lt_b : sInf (minimalSet z D s u) < b := by
      have h : minimalTime z D s u < b := hμ_lt_b
      rwa [minimalTime_eq_sInf] at h
    obtain ⟨a, ha_mem, hab⟩ :=
      exists_lt_of_csInf_lt (minimalSet_nonempty h s u) hsInf_lt_b
    rcases ha_mem with ⟨ω, hrad, hstay, hωu⟩
    have hn := GoodRadial.normalize h (s := s) (ω := ω) ⟨hrad, hstay⟩
    have hnorm : GoodRadial z D s (normalize D ω) ∧
        ∀ t, normalize D ω t = leastTime D (normalize D ω t) := hn
    refine ⟨normalize D ω, hnorm.1, hnorm.2, ?_, ?_⟩
    · exact minimalTime_le_value hnorm.1 u
    · have hval_le : normalize D ω u ≤ a := by
        change leastTime D (ω u) ≤ a
        rw [hωu]
        exact leastTime_le (h.self a)
      calc
        (normalize D ω u : ℝ) ≤ (a : ℝ) := hval_le
        _ < (b : ℝ) := by exact hab
        _ = bval := rfl
        _ ≤ (μ : ℝ) + η / 2 := min_le_right _ _
        _ < (μ : ℝ) + η := by linarith
  · have hμeq : μ = 1 := le_antisymm μ.2.2 (le_of_not_gt hμ1)
    have hω0 := goodRadial_ancestorTime h s
    have hn := hω0.normalize h
    refine ⟨normalize D (ancestorTime z s), hn.1, hn.2, ?_, ?_⟩
    · exact minimalTime_le_value hn.1 u
    · have hle : (normalize D (ancestorTime z s) u : ℝ) ≤ 1 :=
        (normalize D (ancestorTime z s) u).2.2
      have hμcoe : (μ : ℝ) = 1 := by rw [hμeq]; rfl
      linarith

private lemma exists_seq_minimalTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s : I) (u : ℝ) :
    ∃ ω : ℕ → (ℝ → I), (∀ n, GoodRadial z D s (ω n)) ∧
      (∀ n t, ω n t = leastTime D (ω n t)) ∧
      Tendsto (fun n => ω n u) atTop (𝓝 (minimalTime z D s u)) := by
  have hchoice : ∀ n : ℕ, ∃ ω, GoodRadial z D s ω ∧
      (∀ t, ω t = leastTime D (ω t)) ∧
      minimalTime z D s u ≤ ω u ∧
      (ω u : ℝ) < (minimalTime z D s u : ℝ) + 1 / ((n : ℝ) + 1) := by
    intro n
    exact exists_normalized_value_lt_add h s u (by positivity)
  choose ω hgood hnorm hle hlt using hchoice
  refine ⟨ω, hgood, hnorm, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist : ∀ n, dist (ω n u) (minimalTime z D s u) =
      (ω n u : ℝ) - (minimalTime z D s u : ℝ) := by
    intro n
    rw [Subtype.dist_eq, Real.dist_eq]
    rw [abs_of_nonneg]
    exact sub_nonneg.mpr (hle n)
  have hzero : ∀ n, 0 ≤ dist (ω n u) (minimalTime z D s u) := fun n => dist_nonneg
  have hbound : ∀ n, dist (ω n u) (minimalTime z D s u) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    rw [hdist n]
    linarith [hlt n]
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact squeeze_zero hzero hbound hlim

private lemma label_minimalTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (z s)) :
    z (minimalTime z D s u) = u := by
  obtain ⟨ω, hgood, -, htend⟩ := exists_seq_minimalTime h s u
  have hzseq : ∀ n, z (ω n u) = u := fun n => (hgood n).1.label_eq h hu
  have hlim : Tendsto (fun n => z (ω n u)) atTop (𝓝 (z (minimalTime z D s u))) :=
    (z.continuous.tendsto (minimalTime z D s u)).comp htend
  have hlim' : Tendsto (fun n => z (ω n u)) atTop (𝓝 u) := by
    simp [hzseq]
  exact tendsto_nhds_unique hlim hlim'

/-- The minimal geodesic is a radial geodesic. -/
theorem IsPositiveCode.isRadialGeodesic_minimalTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s : I) :
    IsRadialGeodesic z D s (minimalTime z D s) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ω, hgood, -, htend⟩ := exists_seq_minimalTime h s 0
    have hlim := ((continuous_D_left h 0).tendsto (minimalTime z D s 0)).comp htend
    have hlim' : Tendsto (fun n => D 0 (ω n 0)) atTop (𝓝 0) := by
      have hzero : ∀ n, D 0 (ω n 0) = 0 := fun n => (hgood n).1.1
      simp [hzero]
    exact tendsto_nhds_unique hlim hlim'
  · obtain ⟨ω, hgood, -, htend⟩ := exists_seq_minimalTime h s (z s)
    have hlim := ((continuous_D_right h s).tendsto (minimalTime z D s (z s))).comp htend
    have hlim' : Tendsto (fun n => D (ω n (z s)) s) atTop (𝓝 0) := by
      have hzero : ∀ n, D (ω n (z s)) s = 0 := fun n => (hgood n).1.2.1
      simp [hzero]
    exact tendsto_nhds_unique hlim hlim'
  · intro r hr t ht
    have hlower : |t - r| ≤ D (minimalTime z D s r) (minimalTime z D s t) := by
      have habs := h.abs_sub_le (minimalTime z D s r) (minimalTime z D s t)
      rw [label_minimalTime h hr, label_minimalTime h ht, abs_sub_comm] at habs
      exact habs
    rcases le_total r t with hrt | htr
    · rw [abs_of_nonneg (sub_nonneg.mpr hrt)]
      have hlower' : t - r ≤ D (minimalTime z D s r) (minimalTime z D s t) := by
        rwa [abs_of_nonneg (sub_nonneg.mpr hrt)] at hlower
      apply le_antisymm ?_ hlower'
      obtain ⟨ωr, hgr, hnr, htr_tend⟩ := exists_seq_minimalTime h s r
      obtain ⟨ωt, hgt, hnt, htt_tend⟩ := exists_seq_minimalTime h s t
      let Ω : ℕ → (ℝ → I) := fun n => meetPath (ωr n) (ωt n)
      have hΩgood : ∀ n, GoodRadial z D s (Ω n) := by
        intro n
        exact (GoodRadial.meet h (hgr n) (hgt n) (hnr n) (hnt n)).1
      have hΩnorm : ∀ n t', Ω n t' = leastTime D (Ω n t') := by
        intro n
        exact (GoodRadial.meet h (hgr n) (hgt n) (hnr n) (hnt n)).2
      have hΩr_tend : Tendsto (fun n => Ω n r) atTop (𝓝 (minimalTime z D s r)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (tendsto_const_nhds (x := minimalTime z D s r)) htr_tend
          (fun n => minimalTime_le_value (hΩgood n) r)
          (fun n => min_le_left _ _)
      have hΩt_tend : Tendsto (fun n => Ω n t) atTop (𝓝 (minimalTime z D s t)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (tendsto_const_nhds (x := minimalTime z D s t)) htt_tend
          (fun n => minimalTime_le_value (hΩgood n) t)
          (fun n => min_le_right _ _)
      have hp : Tendsto (fun n => (Ω n r, Ω n t)) atTop
          (𝓝 (minimalTime z D s r, minimalTime z D s t)) := by
        simpa [nhds_prod_eq] using hΩr_tend.prodMk hΩt_tend
      have hlim : Tendsto (fun n => D (Ω n r) (Ω n t)) atTop
          (𝓝 (D (minimalTime z D s r) (minimalTime z D s t))) :=
        (h.continuous.tendsto _).comp hp
      have hlim' : Tendsto (fun n => D (Ω n r) (Ω n t)) atTop (𝓝 (t - r)) := by
        have hval : ∀ n, D (Ω n r) (Ω n t) = t - r := fun n =>
          meet_dist_le_one h (hgr n) (hgt n) (hnr n) (hnt n) hr ht hrt
        simp [hval]
      exact (tendsto_nhds_unique hlim hlim').le
    · have hneg : -(t - r) = r - t := by ring
      rw [abs_of_nonpos (sub_nonpos.mpr htr), hneg, h.symm]
      have hlower' : r - t ≤ D (minimalTime z D s t) (minimalTime z D s r) := by
        rw [abs_of_nonpos (sub_nonpos.mpr htr), hneg] at hlower
        rwa [h.symm] at hlower
      apply le_antisymm ?_ hlower'
      have hdist : D (minimalTime z D s t) (minimalTime z D s r) = r - t := by
        obtain ⟨ωt, hgt, hnt, htt_tend⟩ := exists_seq_minimalTime h s t
        obtain ⟨ωr, hgr, hnr, htr_tend⟩ := exists_seq_minimalTime h s r
        let Ω : ℕ → (ℝ → I) := fun n => meetPath (ωt n) (ωr n)
        have hΩgood : ∀ n, GoodRadial z D s (Ω n) := by
          intro n
          exact (GoodRadial.meet h (hgt n) (hgr n) (hnt n) (hnr n)).1
        have hΩt_tend : Tendsto (fun n => Ω n t) atTop (𝓝 (minimalTime z D s t)) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le
            (tendsto_const_nhds (x := minimalTime z D s t)) htt_tend
            (fun n => minimalTime_le_value (hΩgood n) t)
            (fun n => min_le_left _ _)
        have hΩr_tend : Tendsto (fun n => Ω n r) atTop (𝓝 (minimalTime z D s r)) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le
            (tendsto_const_nhds (x := minimalTime z D s r)) htr_tend
            (fun n => minimalTime_le_value (hΩgood n) r)
            (fun n => min_le_right _ _)
        have hp : Tendsto (fun n => (Ω n t, Ω n r)) atTop
            (𝓝 (minimalTime z D s t, minimalTime z D s r)) := by
          simpa [nhds_prod_eq] using hΩt_tend.prodMk hΩr_tend
        have hlim : Tendsto (fun n => D (Ω n t) (Ω n r)) atTop
            (𝓝 (D (minimalTime z D s t) (minimalTime z D s r))) :=
          (h.continuous.tendsto _).comp hp
        have hlim' : Tendsto (fun n => D (Ω n t) (Ω n r)) atTop (𝓝 (r - t)) := by
          have hval : ∀ n, D (Ω n t) (Ω n r) = r - t := fun n =>
            meet_dist_le_one h (hgt n) (hgr n) (hnt n) (hnr n) ht hr htr
          simp [hval]
        exact tendsto_nhds_unique hlim hlim'
      exact hdist.le

private lemma zero_label_eq_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) : z 0 = 0 := by
  rw [← h.zero_left 0, h.self 0]

private lemma ancestorTime_lt_self {g : C(I, ℝ)} (h0 : g 0 = 0) {q : I} {r : ℝ}
    (hr0 : 0 ≤ r) (hrq : r < g q) : ancestorTime g q r < q := by
  refine lt_of_le_of_ne (ancestorTime_le g q r) ?_
  intro hEq
  have heq : g (ancestorTime g q r) = r := apply_ancestorTime h0 hr0 hrq.le
  rw [hEq] at heq
  linarith

/-- The times visited by the minimal geodesic increase strictly. -/
theorem IsPositiveCode.strictMonoOn_minimalTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s : I) :
    StrictMonoOn (minimalTime z D s) (Icc (0 : ℝ) (z s)) := by
  intro r hr t ht hrt
  have hzμt : z (minimalTime z D s t) = t := label_minimalTime h ht
  let Ω : ℝ → I := fun u =>
    if u < t then ancestorTime z (minimalTime z D s t) u else minimalTime z D s u
  have hradial : IsRadialGeodesic z D s Ω := by
    have hω : IsRadialGeodesic z D (minimalTime z D s t)
        (ancestorTime z (minimalTime z D s t)) :=
      h.isRadialGeodesic_ancestorTime (minimalTime z D s t)
    have hω' : IsRadialGeodesic z D s (minimalTime z D s) :=
      h.isRadialGeodesic_minimalTime s
    have hx : t ∈ Icc (0 : ℝ) (z (minimalTime z D s t)) := by
      rw [hzμt]
      exact ⟨ht.1, le_rfl⟩
    have hanc : ancestorTime z (minimalTime z D s t) t = minimalTime z D s t := by
      apply ancestorTime_eq_self
      rw [hzμt]
    have heq : D (ancestorTime z (minimalTime z D s t) t) (minimalTime z D s t) = 0 := by
      rw [hanc]
      exact h.self _
    have hc := IsRadialGeodesic.concat h hω hω' hx ht heq
    simpa [Ω] using hc
  have hstay : ∀ u ∈ Icc (0 : ℝ) (z s), Ω u ≤ s := by
    intro u hu
    by_cases hut : u < t
    · have hμt_le_s : minimalTime z D s t ≤ s := h.minimalTime_le ht
      have hanc := ancestorTime_le z (minimalTime z D s t) u
      change (if u < t then ancestorTime z (minimalTime z D s t) u
        else minimalTime z D s u) ≤ s
      rw [ite_eq_left hut]
      exact le_trans hanc hμt_le_s
    · change (if u < t then ancestorTime z (minimalTime z D s t) u
        else minimalTime z D s u) ≤ s
      rw [ite_eq_right hut]
      exact h.minimalTime_le hu
  have hΩgood : GoodRadial z D s Ω := ⟨hradial, hstay⟩
  have hle : minimalTime z D s r ≤ Ω r := minimalTime_le_value hΩgood r
  have hanc_lt : ancestorTime z (minimalTime z D s t) r < minimalTime z D s t := by
    apply ancestorTime_lt_self (zero_label_eq_zero h) hr.1
    rw [hzμt]
    exact hrt
  have hΩr : Ω r = ancestorTime z (minimalTime z D s t) r := by
    simp [Ω, hrt]
  rw [hΩr] at hle
  exact lt_of_le_of_lt hle hanc_lt

private lemma minimalTime_sSup_left_eq {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {t : ℝ} (ht0 : 0 < t) (hts : t ≤ z s) :
    sSup (minimalTime z D s '' Set.Ico (0 : ℝ) t) = minimalTime z D s t := by
  let μ := minimalTime z D s
  let S : Set I := μ '' Set.Ico (0 : ℝ) t
  let ℓ : I := sSup S
  have hmono : MonotoneOn μ (Icc (0 : ℝ) (z s)) :=
    (h.strictMonoOn_minimalTime s).monotoneOn
  have htmem : t ∈ Icc (0 : ℝ) (z s) := ⟨ht0.le, hts⟩
  have hSne : S.Nonempty := ⟨μ 0, 0, ⟨le_rfl, ht0⟩, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨μ t, ?_⟩
    rintro y ⟨r, hr, rfl⟩
    exact hmono ⟨hr.1, le_trans hr.2.le hts⟩ htmem hr.2.le
  have hℓ_le : ℓ ≤ μ t := csSup_le hSne (by
    rintro y ⟨r, hr, rfl⟩
    exact hmono ⟨hr.1, le_trans hr.2.le hts⟩ htmem hr.2.le)
  let ρ : ℕ → ℝ := fun n => t * ((n : ℝ) / ((n : ℝ) + 2))
  have hρ0 : ∀ n, 0 ≤ ρ n := by
    intro n
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 2) := by positivity
    exact mul_nonneg ht0.le hnonneg
  have hρlt : ∀ n, ρ n < t := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hratio : (n : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hpos]
      linarith
    calc
      ρ n = t * ((n : ℝ) / ((n : ℝ) + 2)) := rfl
      _ < t * 1 := mul_lt_mul_of_pos_left hratio ht0
      _ = t := mul_one t
  have hρmem : ∀ n, ρ n ∈ Icc (0 : ℝ) (z s) := fun n =>
    ⟨hρ0 n, le_trans (hρlt n).le hts⟩
  have hρtend : Tendsto ρ atTop (𝓝 t) := by
    have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop (x := (2 : ℝ))
    have hmul := hratio.const_mul t
    simpa [ρ, mul_one] using hmul
  have hμρ_tend : Tendsto (fun n => μ (ρ n)) atTop (𝓝 ℓ) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨y, hyS, hay⟩ := exists_lt_of_lt_csSup hSne ha
      rcases hyS with ⟨r0, hr0, rfl⟩
      have hev : ∀ᶠ n in atTop, r0 < ρ n :=
        hρtend.eventually (Ioi_mem_nhds hr0.2)
      filter_upwards [hev] with n hrn
      have hle : μ r0 ≤ μ (ρ n) :=
        hmono ⟨hr0.1, le_trans hr0.2.le hts⟩ (hρmem n) hrn.le
      exact lt_of_lt_of_le hay hle
    · intro a ha
      refine Eventually.of_forall fun n => ?_
      have hle : μ (ρ n) ≤ ℓ :=
        le_csSup hSbdd ⟨ρ n, ⟨hρ0 n, hρlt n⟩, rfl⟩
      exact lt_of_le_of_lt hle ha
  have hDseq : Tendsto (fun n => D (μ (ρ n)) (μ t)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n => t - ρ n) atTop (𝓝 0) := by
      have hlim := (tendsto_const_nhds (x := t)).sub hρtend
      simpa using hlim
    refine Tendsto.congr' ?_ hsub
    filter_upwards with n
    have hdist := (h.isRadialGeodesic_minimalTime s).2.2 (ρ n) (hρmem n) t htmem
    rw [abs_of_nonneg (sub_nonneg.mpr (hρlt n).le)] at hdist
    exact hdist.symm
  have hDlim : Tendsto (fun n => D (μ (ρ n)) (μ t)) atTop (𝓝 (D ℓ (μ t))) :=
    ((continuous_D_right h (μ t)).tendsto ℓ).comp hμρ_tend
  have hDℓ : D ℓ (μ t) = 0 := tendsto_nhds_unique hDlim hDseq
  let Ω : ℝ → I := fun u => if u = t then ℓ else μ u
  have hDΩ : ∀ r u : ℝ, D (Ω r) (Ω u) = D (μ r) (μ u) := by
    intro r u
    by_cases hrt : r = t <;> by_cases hut : u = t
    · subst r; subst u
      rw [show Ω t = ℓ by simp [Ω], h.self ℓ, h.self (μ t)]
    · subst r
      have h1 := h.triangle ℓ (μ t) (μ u)
      rw [hDℓ, zero_add] at h1
      have h2 := h.triangle (μ t) ℓ (μ u)
      rw [h.symm (μ t) ℓ, hDℓ, zero_add] at h2
      have hΩt : Ω t = ℓ := by simp [Ω]
      have hΩu : Ω u = μ u := by simp [Ω, hut]
      rw [hΩt, hΩu]
      exact le_antisymm h1 h2
    · subst u
      have hDℓ' : D (μ t) ℓ = 0 := by rwa [h.symm (μ t) ℓ]
      have h1 := h.triangle (μ r) (μ t) ℓ
      rw [hDℓ', add_zero] at h1
      have h2 := h.triangle (μ r) ℓ (μ t)
      rw [hDℓ, add_zero] at h2
      have hΩr : Ω r = μ r := by simp [Ω, hrt]
      have hΩt : Ω t = ℓ := by simp [Ω]
      rw [hΩr, hΩt]
      exact le_antisymm h1 h2
    · have hΩr : Ω r = μ r := by simp [Ω, hrt]
      have hΩu : Ω u = μ u := by simp [Ω, hut]
      rw [hΩr, hΩu]
  have hΩradial : IsRadialGeodesic z D s Ω := by
    have hrad := h.isRadialGeodesic_minimalTime s
    refine ⟨?_, ?_, ?_⟩
    · change D 0 (if (0 : ℝ) = t then ℓ else μ 0) = 0
      rw [ite_eq_right (ne_of_lt ht0)]
      exact hrad.1
    · change D (if (z s) = t then ℓ else μ (z s)) s = 0
      by_cases hzt : z s = t
      · rw [ite_eq_left hzt]
        have hμs : D (μ t) s = 0 := by
          rw [← hzt]
          exact hrad.2.1
        have h1 := h.triangle ℓ (μ t) s
        rw [hDℓ, hμs, zero_add] at h1
        exact le_antisymm h1 (D_nonneg h ℓ s)
      · rw [ite_eq_right hzt]
        exact hrad.2.1
    · intro r hr u hu
      rw [hDΩ r u]
      exact hrad.2.2 r hr u hu
  have hΩstay : ∀ u ∈ Icc (0 : ℝ) (z s), Ω u ≤ s := by
    intro u hu
    by_cases hut : u = t
    · change (if u = t then ℓ else μ u) ≤ s
      rw [ite_eq_left hut]
      exact le_trans hℓ_le (h.minimalTime_le htmem)
    · change (if u = t then ℓ else μ u) ≤ s
      rw [ite_eq_right hut]
      exact h.minimalTime_le hu
  have hΩgood : GoodRadial z D s Ω := ⟨hΩradial, hΩstay⟩
  have hle : μ t ≤ Ω t := minimalTime_le_value hΩgood t
  have hΩt : Ω t = ℓ := by simp [Ω]
  rw [hΩt] at hle
  exact le_antisymm hℓ_le hle

/-- The minimal geodesic is left-continuous, as a function to the times. -/
theorem IsPositiveCode.continuousWithinAt_minimalTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) (z s)) :
    ContinuousWithinAt (minimalTime z D s) (Icc (0 : ℝ) t) t := by
  let μ := minimalTime z D s
  have ht0 : 0 < t := ht.1
  have hts : t ≤ z s := ht.2
  have htmem : t ∈ Icc (0 : ℝ) (z s) := ⟨ht0.le, hts⟩
  have hsup : sSup (μ '' Set.Ico (0 : ℝ) t) = μ t :=
    minimalTime_sSup_left_eq h ht0 hts
  have hmono : MonotoneOn μ (Icc (0 : ℝ) (z s)) :=
    (h.strictMonoOn_minimalTime s).monotoneOn
  change Tendsto μ (𝓝[Icc (0 : ℝ) t] t) (𝓝 (μ t))
  rw [tendsto_order]
  constructor
  · intro a ha
    have ha' : a < sSup (μ '' Set.Ico (0 : ℝ) t) := by rwa [hsup]
    have hSne : (μ '' Set.Ico (0 : ℝ) t).Nonempty :=
      ⟨μ 0, 0, ⟨le_rfl, ht0⟩, rfl⟩
    obtain ⟨y, hyS, hay⟩ := exists_lt_of_lt_csSup hSne ha'
    rcases hyS with ⟨r0, hr0, rfl⟩
    have hmem0 : r0 ∈ Icc (0 : ℝ) (z s) := ⟨hr0.1, le_trans hr0.2.le hts⟩
    have hev : Ioi r0 ∈ 𝓝[Icc (0 : ℝ) t] t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr0.2)
    filter_upwards [self_mem_nhdsWithin, hev] with r hrIcc hrgt
    have hmr : r ∈ Icc (0 : ℝ) (z s) := ⟨hrIcc.1, le_trans hrIcc.2 hts⟩
    exact lt_of_lt_of_le hay (hmono hmem0 hmr hrgt.le)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with r hrIcc
    have hmr : r ∈ Icc (0 : ℝ) (z s) := ⟨hrIcc.1, le_trans hrIcc.2 hts⟩
    exact lt_of_le_of_lt (hmono hmr htmem hrIcc.2) ha

private lemma minimalTime_right_props {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {r1 : ℝ}
    (hr1 : r1 ∈ Icc (0 : ℝ) (z s)) (hr1lt : r1 < z s) :
    sInf (minimalTime z D s '' Set.Ioc r1 (z s)) ∈
        closure (minimalTime z D s '' Icc (0 : ℝ) (z s)) ∧
      D (sInf (minimalTime z D s '' Set.Ioc r1 (z s)))
        (minimalTime z D s r1) = 0 := by
  let μ := minimalTime z D s
  let T : Set I := μ '' Set.Ioc r1 (z s)
  let seq : ℕ → ℝ := fun n => r1 + (z s - r1) * (1 / ((n : ℝ) + 2))
  have hgap : 0 < (z s : ℝ) - r1 := sub_pos.mpr hr1lt
  have hσ_pos : ∀ n, r1 < seq n := by
    intro n
    have h : 0 < (z s - r1) * (1 / ((n : ℝ) + 2)) := by positivity
    simpa [seq] using add_lt_add_left h r1
  have hσ_lt : ∀ n, seq n < z s := by
    intro n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hcoef : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hden
    have hmul : (z s - r1) * (1 / ((n : ℝ) + 2)) ≤ (z s - r1) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hcoef hgap.le
    have hhalf : (z s - r1) * (1 / 2) < z s - r1 := by nlinarith [hgap]
    have : r1 + (z s - r1) * (1 / ((n : ℝ) + 2)) < r1 + (z s - r1) := by linarith
    simpa [seq, sub_add_cancel] using this
  have hσ_mem : ∀ n, seq n ∈ Set.Ioc r1 (z s) := fun n => ⟨hσ_pos n, (hσ_lt n).le⟩
  have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hcomp := h0.comp (tendsto_add_atTop_nat 1)
    have hcomp' : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using hcomp
    have hsim : (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) =
        fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) := by
      funext n
      congr 1
      push_cast
      ring
    rwa [hsim] at hcomp'
  have hσ_tend : Tendsto seq atTop (𝓝 r1) := by
    have hmul := hdiv.const_mul ((z s : ℝ) - r1)
    have hadd := (tendsto_const_nhds (x := r1)).add hmul
    have hzero : r1 + ((z s : ℝ) - r1) * 0 = r1 := by ring
    rw [hzero] at hadd
    refine Tendsto.congr' ?_ hadd
    filter_upwards with n
    simp [seq, div_eq_mul_inv, mul_comm]
  have hTne : T.Nonempty := ⟨μ (seq 0), seq 0, hσ_mem 0, rfl⟩
  have hTbdd : BddBelow T := ⟨0, fun y _ => bot_le⟩
  have hμσ_tend : Tendsto (fun n => μ (seq n)) atTop (𝓝 (sInf T)) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      refine Eventually.of_forall fun n => ?_
      have hle : sInf T ≤ μ (seq n) := sInf_le ⟨seq n, hσ_mem n, rfl⟩
      exact lt_of_lt_of_le ha hle
    · intro a ha
      obtain ⟨y, hyT, hya⟩ := exists_lt_of_csInf_lt hTne ha
      rcases hyT with ⟨r0, hr0, rfl⟩
      have hσ_lt_r0 : ∀ᶠ n in atTop, seq n < r0 :=
        (tendsto_order.mp hσ_tend).2 r0 hr0.1
      filter_upwards [hσ_lt_r0] with n hlt
      have hmono : MonotoneOn μ (Icc (0 : ℝ) (z s)) :=
        (h.strictMonoOn_minimalTime s).monotoneOn
      have hmemσ : seq n ∈ Icc (0 : ℝ) (z s) :=
        ⟨le_trans hr1.1 (hσ_pos n).le, (hσ_lt n).le⟩
      have hmem0 : r0 ∈ Icc (0 : ℝ) (z s) := ⟨le_trans hr1.1 hr0.1.le, hr0.2⟩
      exact lt_of_le_of_lt (hmono hmemσ hmem0 hlt.le) hya
  have hDseq : Tendsto (fun n => D (μ (seq n)) (μ r1)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n => seq n - r1) atTop (𝓝 0) := by
      have hlim := hσ_tend.sub (tendsto_const_nhds (x := r1))
      simpa using hlim
    refine Tendsto.congr' ?_ hsub
    filter_upwards with n
    have hmemσ : seq n ∈ Icc (0 : ℝ) (z s) :=
      ⟨le_trans hr1.1 (hσ_pos n).le, (hσ_lt n).le⟩
    have hdist := (h.isRadialGeodesic_minimalTime s).2.2 (seq n) hmemσ r1 hr1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hσ_pos n).le)] at hdist
    exact hdist.symm
  have hDlim : Tendsto (fun n => D (μ (seq n)) (μ r1)) atTop (𝓝 (D (sInf T) (μ r1))) :=
    ((continuous_D_right h (μ r1)).tendsto (sInf T)).comp hμσ_tend
  have hD0 : D (sInf T) (μ r1) = 0 := tendsto_nhds_unique hDlim hDseq
  have hTsub : T ⊆ μ '' Icc (0 : ℝ) (z s) := by
    rintro y ⟨r, hr, rfl⟩
    exact ⟨r, ⟨le_trans hr1.1 hr.1.le, hr.2⟩, rfl⟩
  have hbcl : sInf T ∈ closure (μ '' Icc (0 : ℝ) (z s)) :=
    closure_mono hTsub (csInf_mem_closure hTne hTbdd)
  simpa [μ, T] using ⟨hbcl, hD0⟩

private lemma GoodRadial.D_eq_minimalTime_of_closure {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I}
    (hω : GoodRadial z D s ω)
    (hs : ∀ a < s, codingDist e a s ≠ 0)
    (hrange : ∀ b ∈ closure (minimalTime z D s '' Icc (0 : ℝ) (z s)),
      ∀ a < b, codingDist e a b ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (z s)) :
    D (ω t) (minimalTime z D s t) = 0 := by
  let μ := minimalTime z D s
  by_contra hDne
  have hDne' : D (ω t) (μ t) ≠ 0 := hDne
  have ht0 : t ≠ 0 := by
    intro ht0
    apply hDne
    subst t
    have hμ0 := h.isRadialGeodesic_minimalTime s
    have h1 := h.triangle (ω 0) 0 (μ 0)
    rw [h.symm (ω 0) 0, hω.1.1, hμ0.1, add_zero] at h1
    exact le_antisymm h1 (D_nonneg h (ω 0) (μ 0))
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hμ_le_ω : μ t ≤ ω t := minimalTime_le_value hω t
  have hμ_lt_ω : μ t < ω t := by
    refine lt_of_le_of_ne hμ_le_ω ?_
    intro heq
    apply hDne
    change D (ω t) (μ t) = 0
    rw [heq]
    exact h.self (ω t)
  have hμlab : z (μ t) = t := label_minimalTime h ht
  have hωlab : z (ω t) = t := hω.1.label_eq h ht
  have hnotApprox : ¬ (z (μ t) = z (ω t) ∧
      z (μ t) = intervalMin z (μ t) (ω t)) := by
    intro hap
    have hzero : D (μ t) (ω t) = 0 := (h.eq_zero_iff (μ t) (ω t)).2 (Or.inr hap)
    have hzero' : D (ω t) (μ t) = 0 := by rwa [h.symm] at hzero
    exact hDne' hzero'
  have hmin_lt : intervalMin z (μ t) (ω t) < t := by
    have hle := intervalMin_le_left z (μ t) (ω t)
    rw [hμlab] at hle
    have hne : intervalMin z (μ t) (ω t) ≠ t := by
      intro heq
      apply hnotApprox
      exact ⟨hμlab.trans hωlab.symm, hμlab.trans heq.symm⟩
    exact lt_of_le_of_ne hle hne
  obtain ⟨x, hx_uIcc, hx_min⟩ := exists_intervalMin z (μ t) (ω t)
  have hx_zlt : z x < t := by
    rw [← hx_min]
    exact hmin_lt
  have hx_bounds : μ t < x ∧ x < ω t := by
    rw [Set.uIcc_of_le hμ_lt_ω.le] at hx_uIcc
    constructor
    · refine lt_of_le_of_ne hx_uIcc.1 ?_
      intro heq
      rw [← heq, hμlab] at hx_zlt
      exact lt_irrefl t hx_zlt
    · refine lt_of_le_of_ne hx_uIcc.2 ?_
      intro heq
      rw [heq, hωlab] at hx_zlt
      exact lt_irrefl t hx_zlt
  let S : Set ℝ := {r | r ∈ Icc (0 : ℝ) (z s) ∧ μ r ≤ x}
  have hSne : S.Nonempty := ⟨t, ht, hx_bounds.1.le⟩
  have hSbdd : BddAbove S := ⟨z s, fun r hr => hr.1.2⟩
  let r1 : ℝ := sSup S
  have ht_le_r1 : t ≤ r1 := le_csSup hSbdd ⟨ht, hx_bounds.1.le⟩
  have hr1_mem : r1 ∈ Icc (0 : ℝ) (z s) := by
    constructor
    · exact le_trans ht.1 ht_le_r1
    · exact csSup_le hSne fun r hr => hr.1.2
  have hr1_pos : 0 < r1 := lt_of_lt_of_le htpos ht_le_r1
  have hS_sub_Icc : S ⊆ Icc (0 : ℝ) r1 := fun r hr =>
    ⟨hr.1.1, le_csSup hSbdd hr⟩
  have hr1_closureS : r1 ∈ closure S := csSup_mem_closure hSne hSbdd
  have hμr1_le_x : μ r1 ≤ x := by
    have hcontS : ContinuousWithinAt μ (Icc (0 : ℝ) r1) r1 :=
      h.continuousWithinAt_minimalTime (s := s) ⟨hr1_pos, hr1_mem.2⟩
    have hlim : Tendsto μ (𝓝[S] r1) (𝓝 (μ r1)) := hcontS.mono hS_sub_Icc
    have : (𝓝[S] r1).NeBot := (mem_closure_iff_nhdsWithin_neBot.mp hr1_closureS)
    exact le_of_tendsto hlim (Eventually.mono self_mem_nhdsWithin fun r hr => hr.2)
  by_cases hr1_eq : r1 = z s
  · have hμr1_lt_s : μ r1 < s := by
      have hx_lt_s : x < s := lt_of_lt_of_le hx_bounds.2 (hω.2 t ht)
      exact lt_of_le_of_lt hμr1_le_x hx_lt_s
    have hμr1_lab : z (μ r1) = r1 := label_minimalTime h hr1_mem
    have hD_end : D (μ r1) s = 0 := by
      rw [hr1_eq]
      exact (h.isRadialGeodesic_minimalTime s).2.1
    have hx_le_s : x ≤ s := le_trans hx_bounds.2.le (hω.2 t ht)
    have hμr1_le_s : μ r1 ≤ s := le_trans hμr1_le_x hx_le_s
    have hx_mem : x ∈ Set.uIcc (μ r1) s := by
      rw [Set.uIcc_of_le hμr1_le_s]
      exact ⟨hμr1_le_x, hx_le_s⟩
    have hmin_le : intervalMin z (μ r1) s ≤ z x :=
      intervalMin_le z (μ r1) s hx_mem
    have hmin_lt_lab : intervalMin z (μ r1) s < z (μ r1) := by
      rw [hμr1_lab]
      exact lt_of_le_of_lt hmin_le (lt_of_lt_of_le hx_zlt ht_le_r1)
    have hcd : codingDist e (μ r1) s = 0 := by
      rcases (h.eq_zero_iff (μ r1) s).1 hD_end with hcd | hap
      · exact hcd
      · exfalso
        exact (ne_of_lt hmin_lt_lab) hap.2.symm
    exact hs (μ r1) hμr1_lt_s hcd
  · have hr1lt : r1 < z s := lt_of_le_of_ne hr1_mem.2 hr1_eq
    let b : I := sInf (μ '' Set.Ioc r1 (z s))
    have hright := minimalTime_right_props h hr1_mem hr1lt
    have hbcl : b ∈ closure (μ '' Icc (0 : ℝ) (z s)) := by
      simpa [b, μ] using hright.1
    have hDmerge : D b (μ r1) = 0 := by
      simpa [b, μ] using hright.2
    have hx_le_b : x ≤ b := by
      change x ≤ sInf (μ '' Set.Ioc r1 (z s))
      apply le_sInf
      rintro y ⟨r, hr, rfl⟩
      have hmem_r : r ∈ Icc (0 : ℝ) (z s) := ⟨le_trans hr1_pos.le hr.1.le, hr.2⟩
      have hnotS : r ∉ S := by
        intro hrS
        exact not_lt_of_ge (le_csSup hSbdd hrS) hr.1
      have hx_lt_μr : x < μ r := by
        refine lt_of_not_ge ?_
        intro hle
        exact hnotS ⟨hmem_r, hle⟩
      exact hx_lt_μr.le
    have hμr1_lab : z (μ r1) = r1 := label_minimalTime h hr1_mem
    have hμr1_neq_x : μ r1 ≠ x := by
      intro heq
      rw [heq] at hμr1_lab
      linarith [hx_zlt, ht_le_r1, hμr1_lab]
    have hμr1_lt_x : μ r1 < x := lt_of_le_of_ne hμr1_le_x hμr1_neq_x
    have hzb : z b = r1 := by
      have habs := h.abs_sub_le b (μ r1)
      rw [hDmerge] at habs
      have h0 : |z b - z (μ r1)| = 0 := le_antisymm habs (abs_nonneg _)
      have hsub := abs_eq_zero.mp h0
      rw [hμr1_lab] at hsub
      linarith
    have hx_neq_b : x ≠ b := by
      intro heq
      rw [heq, hzb] at hx_zlt
      linarith [ht_le_r1]
    have hx_lt_b : x < b := lt_of_le_of_ne hx_le_b hx_neq_b
    have hμr1_le_b : μ r1 ≤ b := le_trans hμr1_le_x hx_le_b
    have hx_mem : x ∈ Set.uIcc (μ r1) b := by
      rw [Set.uIcc_of_le hμr1_le_b]
      exact ⟨hμr1_le_x, hx_le_b⟩
    have hmin_lt_lab : intervalMin z (μ r1) b < z (μ r1) := by
      have hle := intervalMin_le z (μ r1) b hx_mem
      have hzx : z x < z (μ r1) := by
        rw [hμr1_lab]
        exact lt_of_lt_of_le hx_zlt ht_le_r1
      exact lt_of_le_of_lt hle hzx
    have hDμb : D (μ r1) b = 0 := by
      rw [h.symm]
      exact hDmerge
    have hcd : codingDist e (μ r1) b = 0 := by
      rcases (h.eq_zero_iff (μ r1) b).1 hDμb with hcd | hap
      · exact hcd
      · exfalso
        exact (ne_of_lt hmin_lt_lab) hap.2.symm
    have hbcl' : b ∈ closure (minimalTime z D s '' Icc (0 : ℝ) (z s)) := by
      simpa [μ] using hbcl
    exact (hrange b hbcl' (μ r1) (lt_trans hμr1_lt_x hx_lt_b)) hcd

/-- **A criterion for left simplicity.** If neither `s` nor a time of the closure of the range
of the minimal geodesic to `s` codes the same point of the tree as an earlier time, then `s`
is left simple. -/
theorem IsPositiveCode.isLeftSimple_of_closure {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I}
    (hs : ∀ a < s, codingDist e a s ≠ 0)
    (hrange : ∀ b ∈ closure (minimalTime z D s '' Icc (0 : ℝ) (z s)),
      ∀ a < b, codingDist e a b ≠ 0) : IsLeftSimple z D s := by
  intro ω hω hωle t ht
  have hDω := GoodRadial.D_eq_minimalTime_of_closure h ⟨hω, hωle⟩ hs hrange ht
  have hDφ := GoodRadial.D_eq_minimalTime_of_closure h
    (goodRadial_ancestorTime h s) hs hrange ht
  have h1 := h.triangle (ω t) (minimalTime z D s t) (ancestorTime z s t)
  rw [hDω, h.symm (minimalTime z D s t) (ancestorTime z s t), hDφ, add_zero] at h1
  exact le_antisymm h1 (D_nonneg h (ω t) (ancestorTime z s t))

end BrownianMap

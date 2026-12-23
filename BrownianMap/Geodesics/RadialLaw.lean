/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.RadialJump
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Hom.ContinuousEval
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Radial points and times near the greatest radial points

For the labels and distances of a limit of uniform labelled trees, this file shows that the set of
radial points is closed, that the greatest radial point of a given label is attained and is a
measurable function of the labels and distances, and that the set of times near the greatest radial
points of labels `-j ε` is measurable. If the volume of a ball of radius `a` around a uniform time
of a random pseudodistance has a moment of order `11` at most a constant times `a ^ 42`, then the
mean volume of the set of times near the greatest radial points at the scale `ε` is of order
`ε ^ (5 / 2)` as `ε` tends to `0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped unitInterval ENNReal

namespace BrownianMap

private noncomputable def ultraLim (𝒰 : Ultrafilter ℕ) {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (f : ℕ → X) : X :=
  (Ultrafilter.map f 𝒰).lim

private lemma tendsto_ultraLim (𝒰 : Ultrafilter ℕ) {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (f : ℕ → X) : Tendsto f 𝒰 (𝓝 (ultraLim 𝒰 f)) := by
  simpa only [Tendsto, ultraLim, Ultrafilter.coe_map] using
    (Ultrafilter.map f 𝒰).le_nhds_lim

/-- The set of the labels, distances and radial points is closed. -/
theorem isClosed_setOf_isRadialPoint :
    IsClosed {x : (C(I, ℝ) × C(I × I, ℝ)) × I | IsRadialPoint x.1.1 x.1.2 x.2} := by
  rw [← isSeqClosed_iff_isClosed]
  intro p p₀ hp hp_tendsto
  rcases p₀ with ⟨⟨z, D⟩, y⟩
  change IsRadialPoint z D y
  let z_n : ℕ → C(I, ℝ) := fun n => (p n).1.1
  let D_n : ℕ → C(I × I, ℝ) := fun n => (p n).1.2
  let y_n : ℕ → I := fun n => (p n).2
  have hz_tendsto : Tendsto z_n atTop (𝓝 z) := by
    simpa [z_n, Function.comp_def] using
      (continuous_fst.comp continuous_fst).tendsto ((z, D), y) |>.comp hp_tendsto
  have hD_tendsto : Tendsto D_n atTop (𝓝 D) := by
    simpa [D_n, Function.comp_def] using
      (continuous_snd.comp continuous_fst).tendsto ((z, D), y) |>.comp hp_tendsto
  have hy_tendsto : Tendsto y_n atTop (𝓝 y) := by
    simpa [y_n, Function.comp_def] using
      continuous_snd.tendsto ((z, D), y) |>.comp hp_tendsto
  have hzy_tendsto : Tendsto (fun n => z_n n (y_n n)) atTop (𝓝 (z y)) :=
    hz_tendsto.eval hy_tendsto
  have hzy_nonpos : z y ≤ 0 :=
    le_of_tendsto hzy_tendsto (Eventually.of_forall fun n => (hp n).1)
  have hwit : ∀ n, ∃ (m : I) (ω : ℝ → I),
      (∀ s, z_n n m ≤ z_n n s) ∧ ω (-(z_n n (y_n n))) = y_n n ∧
      ∀ r ∈ Icc 0 (-(z_n n (y_n n))),
        ω r ≤ m ∧ z_n n (ω r) = -r ∧ D_n n (0, ω r) = r ∧
          ∀ r' ∈ Icc 0 (-(z_n n (y_n n))), D_n n (ω r, ω r') = |r - r'| :=
    fun n => (hp n).2
  choose m ω hm using hwit
  let r_n : ℕ → ℝ := fun n => -(z_n n (y_n n))
  let r : ℝ := -(z y)
  have hr_tendsto : Tendsto r_n atTop (𝓝 r) := hzy_tendsto.neg
  have hrn_nonneg : ∀ n, 0 ≤ r_n n := fun n => by
    dsimp [r_n]
    linarith [(hp n).1]
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hz_U : Tendsto z_n 𝒰 (𝓝 z) := hz_tendsto.mono_left h𝒰_le
  have hD_U : Tendsto D_n 𝒰 (𝓝 D) := hD_tendsto.mono_left h𝒰_le
  have hy_U : Tendsto y_n 𝒰 (𝓝 y) := hy_tendsto.mono_left h𝒰_le
  have hr_U : Tendsto r_n 𝒰 (𝓝 r) := hr_tendsto.mono_left h𝒰_le
  let m_lim : I := ultraLim 𝒰 m
  have hm_U : Tendsto m 𝒰 (𝓝 m_lim) := tendsto_ultraLim 𝒰 m
  let θ : ℝ → I := fun t => ultraLim 𝒰 (fun n => ω n t)
  have hθ_U : ∀ t : ℝ, Tendsto (fun n => ω n t) 𝒰 (𝓝 (θ t)) :=
    fun t => tendsto_ultraLim 𝒰 (fun n => ω n t)
  let ω_lim : ℝ → I := fun t => if t < r then θ t else y
  have hω_lim_r : ω_lim r = y := by simp [ω_lim]
  have hω_lim_lt : ∀ t : ℝ, t < r → ω_lim t = θ t := by
    intro t ht
    simp [ω_lim, ht]
  have hω_y : ∀ n, ω n (r_n n) = y_n n := fun n => (hm n).2.1
  have hω_le : ∀ n, ∀ t ∈ Icc 0 (r_n n), ω n t ≤ m n :=
    fun n t ht => ((hm n).2.2 t ht).1
  have hω_z : ∀ n, ∀ t ∈ Icc 0 (r_n n), z_n n (ω n t) = -t :=
    fun n t ht => ((hm n).2.2 t ht).2.1
  have hω_D0 : ∀ n, ∀ t ∈ Icc 0 (r_n n), D_n n (0, ω n t) = t :=
    fun n t ht => ((hm n).2.2 t ht).2.2.1
  have hω_D : ∀ n, ∀ t ∈ Icc 0 (r_n n), ∀ t' ∈ Icc 0 (r_n n),
      D_n n (ω n t, ω n t') = |t - t'| :=
    fun n t ht t' ht' => ((hm n).2.2 t ht).2.2.2 t' ht'
  have hmem_lt : ∀ t : ℝ, t < r → ∀ᶠ n in 𝒰, t < r_n n := by
    intro t ht
    have h : ∀ᶠ n in atTop, t < r_n n := hr_tendsto.eventually (Ioi_mem_nhds ht)
    exact h𝒰_le h
  have hm_mem : ∀ n, r_n n ∈ Icc 0 (r_n n) := fun n => ⟨hrn_nonneg n, le_rfl⟩
  have hmin : ∀ s : I, z m_lim ≤ z s := by
    intro s
    have h1 : Tendsto (fun n => z_n n (m n)) 𝒰 (𝓝 (z m_lim)) := hz_U.eval hm_U
    have h2 : Tendsto (fun n => z_n n s) 𝒰 (𝓝 (z s)) :=
      hz_U.eval tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' h1 h2 (fun n => (hm n).1 s)
  refine ⟨hzy_nonpos, m_lim, ω_lim, hmin, ?_, ?_⟩
  · exact hω_lim_r
  · intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htr : t ≤ r := ht.2
    by_cases hlt : t < r
    · have hev_lt : ∀ᶠ n in 𝒰, t < r_n n := hmem_lt t hlt
      have hev_mem : ∀ᶠ n in 𝒰, t ∈ Icc 0 (r_n n) := by
        filter_upwards [hev_lt] with n hn
        exact ⟨ht0, hn.le⟩
      have hω_t_le_m : ω_lim t ≤ m_lim := by
        rw [hω_lim_lt t hlt]
        have h1 : Tendsto (fun n => ω n t) 𝒰 (𝓝 (θ t)) := hθ_U t
        exact le_of_tendsto_of_tendsto h1 hm_U
          (hev_mem.mono fun n hn => hω_le n t hn)
      have hω_t_z : z (ω_lim t) = -t := by
        rw [hω_lim_lt t hlt]
        have h1 : Tendsto (fun n => z_n n (ω n t)) 𝒰 (𝓝 (z (θ t))) :=
          hz_U.eval (hθ_U t)
        have hev_eq : (fun n => z_n n (ω n t)) =ᶠ[𝒰] (fun _ => -t) :=
          hev_mem.mono fun n hn => hω_z n t hn
        have h2 : Tendsto (fun n => z_n n (ω n t)) 𝒰 (𝓝 (-t)) :=
          Tendsto.congr' hev_eq.symm tendsto_const_nhds
        exact tendsto_nhds_unique h1 h2
      have hω_t_D0 : D (0, ω_lim t) = t := by
        rw [hω_lim_lt t hlt]
        have hpair : Tendsto (fun n => ((0 : I), ω n t)) 𝒰 (𝓝 ((0 : I), θ t)) :=
          tendsto_const_nhds.prodMk_nhds (hθ_U t)
        have h1 : Tendsto (fun n => D_n n (0, ω n t)) 𝒰 (𝓝 (D (0, θ t))) :=
          hD_U.eval hpair
        have hev_eq : (fun n => D_n n (0, ω n t)) =ᶠ[𝒰] (fun _ => t) :=
          hev_mem.mono fun n hn => hω_D0 n t hn
        have h2 : Tendsto (fun n => D_n n (0, ω n t)) 𝒰 (𝓝 t) :=
          Tendsto.congr' hev_eq.symm tendsto_const_nhds
        exact tendsto_nhds_unique h1 h2
      refine ⟨hω_t_le_m, hω_t_z, hω_t_D0, ?_⟩
      intro t' ht'
      have ht'_tr : t' ≤ r := ht'.2
      by_cases ht'_lt : t' < r
      · rw [hω_lim_lt t hlt, hω_lim_lt t' ht'_lt]
        have hev_lt' : ∀ᶠ n in 𝒰, t' < r_n n := hmem_lt t' ht'_lt
        have hev_mem' : ∀ᶠ n in 𝒰, t' ∈ Icc 0 (r_n n) := by
          filter_upwards [hev_lt'] with n hn
          exact ⟨ht'.1, hn.le⟩
        have hpair : Tendsto (fun n => (ω n t, ω n t')) 𝒰 (𝓝 (θ t, θ t')) :=
          (hθ_U t).prodMk_nhds (hθ_U t')
        have h1 : Tendsto (fun n => D_n n (ω n t, ω n t')) 𝒰 (𝓝 (D (θ t, θ t'))) :=
          hD_U.eval hpair
        have hev_eq : (fun n => D_n n (ω n t, ω n t')) =ᶠ[𝒰] (fun _ => |t - t'|) := by
          filter_upwards [hev_mem, hev_mem'] with n hn hn'
          exact hω_D n t hn t' hn'
        have h2 : Tendsto (fun n => D_n n (ω n t, ω n t')) 𝒰 (𝓝 |t - t'|) :=
          Tendsto.congr' hev_eq.symm tendsto_const_nhds
        exact tendsto_nhds_unique h1 h2
      · have ht'_eq : t' = r := le_antisymm ht'_tr (not_lt.mp ht'_lt)
        subst ht'_eq
        rw [hω_lim_lt t hlt, hω_lim_r]
        have hpair : Tendsto (fun n => (ω n t, y_n n)) 𝒰 (𝓝 (θ t, y)) :=
          (hθ_U t).prodMk_nhds hy_U
        have h1 : Tendsto (fun n => D_n n (ω n t, y_n n)) 𝒰 (𝓝 (D (θ t, y))) :=
          hD_U.eval hpair
        have hev_eq : (fun n => D_n n (ω n t, y_n n)) =ᶠ[𝒰] (fun n => |t - r_n n|) := by
          filter_upwards [hev_mem] with n hn
          rw [← hω_y n]
          exact hω_D n t hn (r_n n) (hm_mem n)
        have h2 : Tendsto (fun n => D_n n (ω n t, y_n n)) 𝒰 (𝓝 |t - r|) := by
          have hbase : Tendsto (fun n => |t - r_n n|) 𝒰 (𝓝 |t - r|) :=
            (tendsto_const_nhds.sub hr_U).abs
          exact Tendsto.congr' hev_eq.symm hbase
        exact tendsto_nhds_unique h1 h2
    · have ht_eq : t = r := le_antisymm htr (not_lt.mp hlt)
      subst ht_eq
      rw [hω_lim_r]
      have hy_le_m : y ≤ m_lim := by
        have h1 : Tendsto y_n 𝒰 (𝓝 y) := hy_U
        exact le_of_tendsto_of_tendsto h1 hm_U
          (Eventually.of_forall fun n => by
            have h := hω_le n (r_n n) (hm_mem n)
            rwa [hω_y n] at h)
      have hy_z : z y = -r := by
        dsimp [r]
        ring
      have hy_D0 : D (0, y) = r := by
        have hpair : Tendsto (fun n => ((0 : I), y_n n)) 𝒰 (𝓝 ((0 : I), y)) :=
          tendsto_const_nhds.prodMk_nhds hy_U
        have h1 : Tendsto (fun n => D_n n (0, y_n n)) 𝒰 (𝓝 (D (0, y))) :=
          hD_U.eval hpair
        have hev_eq : (fun n => D_n n (0, y_n n)) =ᶠ[𝒰] r_n :=
          Eventually.of_forall fun n => by
            have h := hω_D0 n (r_n n) (hm_mem n)
            rwa [hω_y n] at h
        have h2 : Tendsto (fun n => D_n n (0, y_n n)) 𝒰 (𝓝 r) :=
          Tendsto.congr' hev_eq.symm hr_U
        exact tendsto_nhds_unique h1 h2
      refine ⟨hy_le_m, hy_z, hy_D0, ?_⟩
      intro t' ht'
      have ht'_tr : t' ≤ r := ht'.2
      by_cases ht'_lt : t' < r
      · rw [hω_lim_lt t' ht'_lt]
        have hev_lt' : ∀ᶠ n in 𝒰, t' < r_n n := hmem_lt t' ht'_lt
        have hev_mem' : ∀ᶠ n in 𝒰, t' ∈ Icc 0 (r_n n) := by
          filter_upwards [hev_lt'] with n hn
          exact ⟨ht'.1, hn.le⟩
        have hpair : Tendsto (fun n => (y_n n, ω n t')) 𝒰 (𝓝 (y, θ t')) :=
          hy_U.prodMk_nhds (hθ_U t')
        have h1 : Tendsto (fun n => D_n n (y_n n, ω n t')) 𝒰 (𝓝 (D (y, θ t'))) :=
          hD_U.eval hpair
        have hev_eq : (fun n => D_n n (y_n n, ω n t')) =ᶠ[𝒰] (fun n => |r_n n - t'|) := by
          filter_upwards [hev_mem'] with n hn
          rw [← hω_y n]
          exact hω_D n (r_n n) (hm_mem n) t' hn
        have hev_abs : (fun n => |r_n n - t'|) =ᶠ[𝒰] (fun n => r_n n - t') := by
          filter_upwards [hev_lt'] with n hn
          exact abs_of_nonneg (by linarith)
        have hev_eq2 : (fun n => D_n n (y_n n, ω n t')) =ᶠ[𝒰] (fun n => r_n n - t') :=
          hev_eq.trans hev_abs
        have h2 : Tendsto (fun n => D_n n (y_n n, ω n t')) 𝒰 (𝓝 (r - t')) := by
          have hbase : Tendsto (fun n => r_n n - t') 𝒰 (𝓝 (r - t')) :=
            hr_U.sub tendsto_const_nhds
          exact Tendsto.congr' hev_eq2.symm hbase
        have heq : D (y, θ t') = r - t' := tendsto_nhds_unique h1 h2
        rw [heq]
        exact (abs_of_nonneg (by linarith)).symm
      · have ht'_eq : t' = r := le_antisymm ht'_tr (not_lt.mp ht'_lt)
        subst ht'_eq
        rw [hω_lim_r]
        have hpair : Tendsto (fun n => (y_n n, y_n n)) 𝒰 (𝓝 (y, y)) :=
          hy_U.prodMk_nhds hy_U
        have h1 : Tendsto (fun n => D_n n (y_n n, y_n n)) 𝒰 (𝓝 (D (y, y))) :=
          hD_U.eval hpair
        have h2 : Tendsto (fun n => D_n n (y_n n, y_n n)) 𝒰 (𝓝 0) := by
          have hev_eq : (fun n => D_n n (y_n n, y_n n)) =ᶠ[𝒰] (fun _ => 0) :=
            Eventually.of_forall fun n => by
              have h := hω_D n (r_n n) (hm_mem n) (r_n n) (hm_mem n)
              rw [hω_y n] at h
              simpa using h
          exact Tendsto.congr' hev_eq.symm tendsto_const_nhds
        have heq : D (y, y) = 0 := tendsto_nhds_unique h1 h2
        rw [heq]
        simp

/-- If there is a radial point of label `-r`, then `greatestRadial z D r` is the greatest one. -/
theorem isGreatest_greatestRadial {z : C(I, ℝ)} {D : C(I × I, ℝ)} {r : ℝ} {y : I}
    (h : IsRadialPoint z D y) (hy : z y = -r) :
    IsGreatest {y | IsRadialPoint z D y ∧ z y = -r} (greatestRadial z D r) := by
  let T : Set I := {y | IsRadialPoint z D y ∧ z y = -r}
  have hcont : Continuous fun t : I => ((z, D), t) :=
    continuous_const.prodMk continuous_id
  have hT_closed : IsClosed T := by
    have h1 : IsClosed {t : I | ((z, D), t) ∈
        {x : (C(I, ℝ) × C(I × I, ℝ)) × I | IsRadialPoint x.1.1 x.1.2 x.2}} :=
      isClosed_setOf_isRadialPoint.preimage hcont
    have h2 : IsClosed {t : I | z t = -r} := isClosed_eq z.continuous continuous_const
    simpa [T, Set.ofPred_and] using h1.inter h2
  have hT_nonempty : T.Nonempty := ⟨y, h, hy⟩
  have hT_bdd : BddAbove T := ⟨1, fun t _ => t.property.2⟩
  have hT_mem : sSup T ∈ T := hT_closed.csSup_mem hT_nonempty hT_bdd
  exact ⟨hT_mem, fun b hb => le_csSup hT_bdd hb⟩

/-- The greatest radial point of a given label is a measurable function of the labels and
the distances. -/
theorem measurable_greatestRadial (r : ℝ) :
    Measurable fun x : C(I, ℝ) × C(I × I, ℝ) => greatestRadial x.1 x.2 r := by
  apply measurable_of_Ici
  intro q
  by_cases hq : q = 0
  · have hpre : (fun x : C(I, ℝ) × C(I × I, ℝ) => greatestRadial x.1 x.2 r) ⁻¹' Ici q = univ := by
      ext x
      simp [hq]
    rw [hpre]
    exact MeasurableSet.univ
  · have hqpos : 0 < q := lt_of_le_of_ne q.property.1 (Ne.symm hq)
    let E : Set (C(I, ℝ) × C(I × I, ℝ)) :=
      {x | ∃ y : I, IsRadialPoint x.1 x.2 y ∧ x.1 y = -r ∧ q ≤ y}
    have hpre : (fun x : C(I, ℝ) × C(I × I, ℝ) => greatestRadial x.1 x.2 r) ⁻¹' Ici q = E := by
      ext x
      constructor
      · intro hx
        let T : Set I := {y | IsRadialPoint x.1 x.2 y ∧ x.1 y = -r}
        have hT_nonempty : T.Nonempty := by
          by_contra hne
          have hsup : sSup T = 0 := by
            rw [Set.not_nonempty_iff_eq_empty.mp hne]
            exact csSup_empty
          have hx' : q ≤ greatestRadial x.1 x.2 r := hx
          change q ≤ sSup T at hx'
          rw [hsup] at hx'
          exact not_lt_of_ge hx' hqpos
        have hT_bdd : BddAbove T := ⟨1, fun t _ => t.property.2⟩
        have hcont : Continuous fun t : I => ((x.1, x.2), t) :=
          continuous_const.prodMk continuous_id
        have hT_closed : IsClosed T := by
          have h1 : IsClosed {t : I | ((x.1, x.2), t) ∈
              {p : (C(I, ℝ) × C(I × I, ℝ)) × I | IsRadialPoint p.1.1 p.1.2 p.2}} :=
            isClosed_setOf_isRadialPoint.preimage hcont
          have h2 : IsClosed {t : I | x.1 t = -r} := isClosed_eq x.1.continuous continuous_const
          simpa [T, Set.ofPred_and] using h1.inter h2
        have hmem : sSup T ∈ T := hT_closed.csSup_mem hT_nonempty hT_bdd
        have hx' : q ≤ greatestRadial x.1 x.2 r := hx
        change q ≤ sSup T at hx'
        exact ⟨sSup T, hmem.1, hmem.2, hx'⟩
      · rintro ⟨y, hyrad, hyz, hqy⟩
        have hgreat := isGreatest_greatestRadial hyrad hyz
        exact le_trans hqy (hgreat.2 ⟨hyrad, hyz⟩)
    let S' : Set ((C(I, ℝ) × C(I × I, ℝ)) × I) :=
      {p | IsRadialPoint p.1.1 p.1.2 p.2 ∧ p.1.1 p.2 = -r ∧ q ≤ p.2}
    have heval : Continuous fun p : (C(I, ℝ) × C(I × I, ℝ)) × I => p.1.1 p.2 :=
      Continuous.eval (continuous_fst.comp continuous_fst) continuous_snd
    have hS'_closed : IsClosed S' := by
      have h1 : IsClosed S' := by
        have hrad : IsClosed {p : (C(I, ℝ) × C(I × I, ℝ)) × I |
            IsRadialPoint p.1.1 p.1.2 p.2} := isClosed_setOf_isRadialPoint
        have heq : IsClosed {p : (C(I, ℝ) × C(I × I, ℝ)) × I | p.1.1 p.2 = -r} :=
          isClosed_eq heval continuous_const
        have hge : IsClosed {p : (C(I, ℝ) × C(I × I, ℝ)) × I | q ≤ p.2} :=
          isClosed_Ici.preimage continuous_snd
        simpa [S', Set.ofPred_and] using hrad.inter (heq.inter hge)
      exact h1
    have hEclosed : IsClosed E := by
      have heq : Prod.fst '' S' = E := by
        ext x
        simp [S', E]
      rw [← heq]
      exact isClosedMap_fst_of_compactSpace S' hS'_closed
    rw [hpre]
    exact hEclosed.measurableSet

/-- The set `(labels, distances)` for which there is a radial point of label `-r` is closed. -/
private lemma isClosed_setOf_exists_isRadialPoint (r : ℝ) :
    IsClosed {p : C(I, ℝ) × C(I × I, ℝ) | ∃ y : I, IsRadialPoint p.1 p.2 y ∧ p.1 y = -r} := by
  let S' : Set ((C(I, ℝ) × C(I × I, ℝ)) × I) :=
    {p | IsRadialPoint p.1.1 p.1.2 p.2 ∧ p.1.1 p.2 = -r}
  have heval : Continuous fun p : (C(I, ℝ) × C(I × I, ℝ)) × I => p.1.1 p.2 :=
    Continuous.eval (continuous_fst.comp continuous_fst) continuous_snd
  have hS'_closed : IsClosed S' := by
    have heq : IsClosed {p : (C(I, ℝ) × C(I × I, ℝ)) × I | p.1.1 p.2 = -r} :=
      isClosed_eq heval continuous_const
    have h := isClosed_setOf_isRadialPoint.inter heq
    simpa [S', Set.ofPred_and] using h
  have heq : Prod.fst '' S' =
      {p : C(I, ℝ) × C(I × I, ℝ) | ∃ y : I, IsRadialPoint p.1 p.2 y ∧ p.1 y = -r} := by
    ext x
    simp [S']
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace S' hS'_closed

/-- The set of the labels, distances and times near a greatest radial point is measurable. -/
theorem measurableSet_setOf_isNearRadial (K ε : ℝ) :
    MeasurableSet {x : (C(I, ℝ) × C(I × I, ℝ)) × I | IsNearRadial x.1.1 x.1.2 K ε x.2} := by
  let A : ℕ → Set ((C(I, ℝ) × C(I × I, ℝ)) × I) := fun j =>
    {x | j * ε ≤ K ∧ (∃ y, IsRadialPoint x.1.1 x.1.2 y ∧ x.1.1 y = -(j * ε)) ∧
      x.1.2 (x.2, greatestRadial x.1.1 x.1.2 (j * ε)) ≤ 4 * ε}
  have hAunion : {x : (C(I, ℝ) × C(I × I, ℝ)) × I | IsNearRadial x.1.1 x.1.2 K ε x.2} =
      ⋃ j : ℕ, A j := by
    ext x
    simp [IsNearRadial, A]
  rw [hAunion]
  apply MeasurableSet.iUnion
  intro j
  by_cases hjk : (j : ℝ) * ε ≤ K
  · have hB : MeasurableSet {x : (C(I, ℝ) × C(I × I, ℝ)) × I |
        ∃ y, IsRadialPoint x.1.1 x.1.2 y ∧ x.1.1 y = -(j * ε)} :=
      ((isClosed_setOf_exists_isRadialPoint (r := (j : ℝ) * ε)).preimage
        continuous_fst).measurableSet
    have hgreat : Measurable fun x : (C(I, ℝ) × C(I × I, ℝ)) × I =>
        greatestRadial x.1.1 x.1.2 (j * ε) :=
      (measurable_greatestRadial (j * ε)).comp measurable_fst
    have hD : Measurable fun x : (C(I, ℝ) × C(I × I, ℝ)) × I => x.1.2 :=
      continuous_snd.comp continuous_fst |>.measurable
    have hcomp : Measurable fun x : (C(I, ℝ) × C(I × I, ℝ)) × I =>
        (x.1.2, (x.2, greatestRadial x.1.1 x.1.2 (j * ε))) :=
      hD.prodMk (measurable_snd.prodMk hgreat)
    have hg : Measurable fun x : (C(I, ℝ) × C(I × I, ℝ)) × I =>
        x.1.2 (x.2, greatestRadial x.1.1 x.1.2 (j * ε)) :=
      continuous_eval.measurable.comp hcomp
    have hC : MeasurableSet {x : (C(I, ℝ) × C(I × I, ℝ)) × I |
        x.1.2 (x.2, greatestRadial x.1.1 x.1.2 (j * ε)) ≤ 4 * ε} :=
      (isClosed_Iic.measurableSet).preimage hg
    have hAj : A j = {x | j * ε ≤ K} ∩ {x | ∃ y, IsRadialPoint x.1.1 x.1.2 y ∧
        x.1.1 y = -(j * ε)} ∩ {x | x.1.2 (x.2, greatestRadial x.1.1 x.1.2 (j * ε)) ≤ 4 * ε} := by
      ext x
      simp [A, and_assoc]
    rw [hAj]
    have hconst : MeasurableSet {x : (C(I, ℝ) × C(I × I, ℝ)) × I | (j : ℝ) * ε ≤ K} := by
      have hset : {x : (C(I, ℝ) × C(I × I, ℝ)) × I | (j : ℝ) * ε ≤ K} = univ := by
        ext x
        simp [hjk]
      rw [hset]
      exact MeasurableSet.univ
    exact (hconst.inter hB).inter hC
  · have hAempty : A j = ∅ := by
      ext x
      simp [A, hjk]
    rw [hAempty]
    exact MeasurableSet.empty

/-- The integrated `p`-th moment of the volume of a ball is measurable in the pseudodistance. -/
private lemma measurable_ballVolume (a : ℝ) (p : ℕ) :
    Measurable fun D : C(I × I, ℝ) =>
      ∫⁻ s : I, volume {t : I | D (s, t) ≤ a} ^ p ∂volume := by
  have hc : Continuous fun y : (C(I × I, ℝ) × I) × I => y.1.1 (y.1.2, y.2) :=
    Continuous.eval (continuous_fst.comp continuous_fst)
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hS : MeasurableSet {y : (C(I × I, ℝ) × I) × I | y.1.1 (y.1.2, y.2) ≤ a} :=
    (isClosed_Iic.preimage hc).measurableSet
  have hm : Measurable fun y : C(I × I, ℝ) × I => volume {t : I | y.1 (y.2, t) ≤ a} :=
    measurable_measure_prodMk_left hS
  have hm2 : Measurable fun y : C(I × I, ℝ) × I =>
      volume {t : I | y.1 (y.2, t) ≤ a} ^ p :=
    hm.pow_const p
  have hfin : Measurable (Function.uncurry fun (D : C(I × I, ℝ)) (s : I) =>
      volume {t : I | D (s, t) ≤ a} ^ p) := hm2
  exact hfin.lintegral_prod_right

/-- The volume of a ball of radius `4 ε` around a point is controlled by the moment of
the volume of balls of radius `8 ε`. -/
private lemma volume_ball_le_V_rpow {D : C(I × I, ℝ)}
    (hD : IsPseudoDist fun s t => D (s, t)) {ε : ℝ} (y : I) :
    volume {u : I | D (u, y) ≤ 4 * ε} ≤
      (∫⁻ s : I, volume {t : I | D (s, t) ≤ 8 * ε} ^ 11 ∂volume) ^ (1 / 12 : ℝ) := by
  let B : Set I := {u : I | D (u, y) ≤ 4 * ε}
  let C : I → Set I := fun s => {t : I | D (s, t) ≤ 8 * ε}
  have hB_meas : MeasurableSet B := by
    have hc : Continuous fun u : I => D (u, y) :=
      D.continuous.comp (continuous_id.prodMk continuous_const)
    exact (isClosed_Iic.preimage hc).measurableSet
  have hsub : ∀ s ∈ B, B ⊆ C s := by
    intro s hs t ht
    change D (s, t) ≤ 8 * ε
    calc D (s, t) ≤ D (s, y) + D (y, t) := hD.triangle s y t
      _ = D (s, y) + D (t, y) := by rw [hD.symm y t]
      _ ≤ 4 * ε + 4 * ε := add_le_add hs ht
      _ = 8 * ε := by ring
  have hV_ge : (volume B) ^ 12 ≤ ∫⁻ s : I, volume (C s) ^ 11 ∂volume := by
    calc (volume B) ^ 12 = (volume B) ^ 11 * volume B := by
          rw [show (12 : ℕ) = 11 + 1 by norm_num, pow_succ]
      _ = ∫⁻ s in B, (volume B) ^ 11 ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ s in B, volume (C s) ^ 11 ∂volume := by
          apply setLIntegral_mono' hB_meas
          intro s hs
          exact pow_le_pow_left' (measure_mono (hsub s hs)) 11
      _ ≤ ∫⁻ s : I, volume (C s) ^ 11 ∂volume := setLIntegral_le_lintegral _ _
  have hV_ge' : (volume B) ^ (12 : ℝ) ≤ ∫⁻ s : I, volume (C s) ^ 11 ∂volume := by
    simpa [ENNReal.rpow_natCast] using hV_ge
  have h := ENNReal.rpow_le_rpow hV_ge' (by norm_num : (0 : ℝ) ≤ 1 / 12)
  rw [← ENNReal.rpow_mul, show (12 : ℝ) * (1 / 12) = 1 by norm_num,
    ENNReal.rpow_one] at h
  exact h

/-- **Few times are near the greatest radial points.** Let `D` be a random pseudodistance on the
times such that the volume of the ball of radius `a` around a uniform time has a moment of order
`11` at most a constant times `a ^ 42`. Then the mean of the measure of the set of times near the
greatest radial points at the scale `ε` is at most `(K / ε + 1) * (C * (8 ε) ^ 42) ^ (1 / 12)`, of
order `ε ^ (5 / 2)` as `ε` tends to `0`. -/
theorem lintegral_volume_isNearRadial_le {π : Measure (C(I, ℝ) × C(I × I, ℝ))}
    [IsProbabilityMeasure π] (hD : ∀ᵐ x ∂π, IsPseudoDist fun s t => x.2 (s, t)) {C : ℝ}
    (hC : 0 ≤ C)
    (hvol : ∀ a : ℝ, 0 < a → ∫⁻ x, ∫⁻ s,
      volume {t : I | x.2 (s, t) ≤ a} ^ 11 ∂volume ∂π ≤ ENNReal.ofReal (C * a ^ 42))
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∫⁻ x, volume {u : I | IsNearRadial x.1 x.2 K ε u} ∂π ≤
      ENNReal.ofReal ((K / ε + 1) * (C * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)) := by
  classical
  let V : C(I, ℝ) × C(I × I, ℝ) → ℝ≥0∞ := fun x =>
    ∫⁻ s : I, volume {t : I | x.2 (s, t) ≤ 8 * ε} ^ 11 ∂volume
  have hVmeas : Measurable V :=
    (measurable_ballVolume (8 * ε) 11).comp measurable_snd
  have hVmeas_rpow : Measurable fun x => V x ^ (1 / 12 : ℝ) :=
    hVmeas.pow_const (1 / 12 : ℝ)
  have hpoint : ∀ z : C(I, ℝ), ∀ D : C(I × I, ℝ),
      IsPseudoDist (fun s t : I => D (s, t)) →
      volume {u : I | IsNearRadial z D K ε u} ≤
        ENNReal.ofReal (K / ε + 1) *
          (∫⁻ s : I, volume {t : I | D (s, t) ≤ 8 * ε} ^ 11 ∂volume) ^ (1 / 12 : ℝ) := by
    intro z D hDz
    let V0 : ℝ≥0∞ := ∫⁻ s : I, volume {t : I | D (s, t) ≤ 8 * ε} ^ 11 ∂volume
    let M : ℕ := Nat.floor (K / ε)
    let B : ℕ → Set I := fun j =>
      if h : ∃ y, IsRadialPoint z D y ∧ z y = -(j * ε) then
        {u : I | D (u, greatestRadial z D (j * ε)) ≤ 4 * ε}
      else ∅
    have hB_le : ∀ j : ℕ, volume (B j) ≤ V0 ^ (1 / 12 : ℝ) := by
      intro j
      by_cases h : ∃ y, IsRadialPoint z D y ∧ z y = -(j * ε)
      · have hB_eq : B j = {u : I | D (u, greatestRadial z D (j * ε)) ≤ 4 * ε} := by
          dsimp [B]
          rw [ite_eq_left h]
        rw [hB_eq]
        exact volume_ball_le_V_rpow hDz (greatestRadial z D (j * ε))
      · have hB_empty : B j = ∅ := by
          dsimp [B]
          rw [ite_eq_right h]
        rw [hB_empty]
        simp
    have hsub_union : {u : I | IsNearRadial z D K ε u} ⊆
        ⋃ j ∈ Finset.range (M + 1), B j := by
      intro u hu
      rcases hu with ⟨j, hjk, hrad, hdu⟩
      have hj_le : (j : ℝ) ≤ K / ε := by
        rw [le_div_iff₀ hε]
        exact hjk
      have hj_floor : j ≤ M := Nat.le_floor hj_le
      have hj_mem : j ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_floor)
      refine Set.mem_biUnion hj_mem ?_
      have hB_eq : B j = {u : I | D (u, greatestRadial z D (j * ε)) ≤ 4 * ε} := by
        dsimp [B]
        rw [ite_eq_left hrad]
      rw [hB_eq]
      exact hdu
    have hvol_le : volume {u : I | IsNearRadial z D K ε u} ≤
        ∑ j ∈ Finset.range (M + 1), volume (B j) := by
      calc volume {u : I | IsNearRadial z D K ε u}
          ≤ volume (⋃ j ∈ Finset.range (M + 1), B j) := measure_mono hsub_union
        _ ≤ ∑ j ∈ Finset.range (M + 1), volume (B j) := measure_biUnion_finset_le _ _
    have hsum_le : ∑ j ∈ Finset.range (M + 1), volume (B j) ≤
        ∑ _j ∈ Finset.range (M + 1), V0 ^ (1 / 12 : ℝ) :=
      Finset.sum_le_sum (fun j _ => hB_le j)
    have hsum_const : ∑ _j ∈ Finset.range (M + 1), V0 ^ (1 / 12 : ℝ) =
        ((M + 1 : ℕ) : ℝ≥0∞) * V0 ^ (1 / 12 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hM_le : ((M + 1 : ℕ) : ℝ) ≤ K / ε + 1 := by
      have hM : (M : ℝ) ≤ K / ε := by
        dsimp [M]
        exact Nat.floor_le (by positivity : (0 : ℝ) ≤ K / ε)
      push_cast
      linarith
    have hcard_le : ((M + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (K / ε + 1) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hM_le
    calc volume {u : I | IsNearRadial z D K ε u}
        ≤ ∑ j ∈ Finset.range (M + 1), volume (B j) := hvol_le
      _ ≤ ∑ _j ∈ Finset.range (M + 1), V0 ^ (1 / 12 : ℝ) := hsum_le
      _ = ((M + 1 : ℕ) : ℝ≥0∞) * V0 ^ (1 / 12 : ℝ) := hsum_const
      _ ≤ ENNReal.ofReal (K / ε + 1) * V0 ^ (1 / 12 : ℝ) := by
          gcongr
  have hbound_ae : ∀ᵐ x ∂π, volume {u : I | IsNearRadial x.1 x.2 K ε u} ≤
      ENNReal.ofReal (K / ε + 1) * V x ^ (1 / 12 : ℝ) := by
    filter_upwards [hD] with x hDx
    exact hpoint x.1 x.2 hDx
  have hstep1 : ∫⁻ x, volume {u : I | IsNearRadial x.1 x.2 K ε u} ∂π ≤
      ENNReal.ofReal (K / ε + 1) * ∫⁻ x, V x ^ (1 / 12 : ℝ) ∂π := by
    calc ∫⁻ x, volume {u : I | IsNearRadial x.1 x.2 K ε u} ∂π
        ≤ ∫⁻ x, ENNReal.ofReal (K / ε + 1) * V x ^ (1 / 12 : ℝ) ∂π :=
            lintegral_mono_ae hbound_ae
      _ = ENNReal.ofReal (K / ε + 1) * ∫⁻ x, V x ^ (1 / 12 : ℝ) ∂π :=
            lintegral_const_mul _ hVmeas_rpow
  have hHolder : ∫⁻ x, V x ^ (1 / 12 : ℝ) ∂π ≤ (∫⁻ x, V x ∂π) ^ (1 / 12 : ℝ) := by
    have hpq : (12 : ℝ).HolderConjugate (12 / 11 : ℝ) :=
      ⟨by norm_num, by norm_num, by norm_num⟩
    let f0 : C(I, ℝ) × C(I × I, ℝ) → ℝ≥0∞ := fun x => V x ^ (1 / 12 : ℝ)
    let g0 : C(I, ℝ) × C(I × I, ℝ) → ℝ≥0∞ := fun _ => 1
    have hf : AEMeasurable f0 π := hVmeas_rpow.aemeasurable
    have hg : AEMeasurable g0 π := aemeasurable_const
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq π hpq hf hg
    have hL : ∫⁻ x : C(I, ℝ) × C(I × I, ℝ), (f0 * g0) x ∂π =
        ∫⁻ x, V x ^ (1 / 12 : ℝ) ∂π := by simp [f0, g0]
    have hR1 : (∫⁻ x : C(I, ℝ) × C(I × I, ℝ), f0 x ^ (12 : ℝ) ∂π) =
        ∫⁻ x, V x ∂π := by
      apply lintegral_congr
      intro x
      dsimp [f0]
      rw [← ENNReal.rpow_mul, show (1 / 12 : ℝ) * 12 = 1 by norm_num, ENNReal.rpow_one]
    have hR2 : (∫⁻ x : C(I, ℝ) × C(I × I, ℝ), g0 x ^ (12 / 11 : ℝ) ∂π) = 1 := by
      simp [g0, ENNReal.one_rpow, measure_univ]
    calc ∫⁻ x, V x ^ (1 / 12 : ℝ) ∂π
        = ∫⁻ x, (f0 * g0) x ∂π := hL.symm
      _ ≤ (∫⁻ x, f0 x ^ (12 : ℝ) ∂π) ^ (1 / 12 : ℝ) *
            (∫⁻ x, g0 x ^ (12 / 11 : ℝ) ∂π) ^ (1 / (12 / 11) : ℝ) := h
      _ = (∫⁻ x, V x ∂π) ^ (1 / 12 : ℝ) := by
            rw [hR1, hR2, ENNReal.one_rpow, mul_one]
  have hvol8 : ∫⁻ x, V x ∂π ≤ ENNReal.ofReal (C * (8 * ε) ^ 42) := by
    have h8 : 0 < 8 * ε := by positivity
    simpa [V] using hvol (8 * ε) h8
  have hVrpow_le : (∫⁻ x, V x ∂π) ^ (1 / 12 : ℝ) ≤
      ENNReal.ofReal ((C * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)) := by
    have h := ENNReal.rpow_le_rpow hvol8 (by norm_num : (0 : ℝ) ≤ 1 / 12)
    have hx : 0 ≤ C * (8 * ε) ^ 42 := by positivity
    calc (∫⁻ x, V x ∂π) ^ (1 / 12 : ℝ)
        ≤ (ENNReal.ofReal (C * (8 * ε) ^ 42)) ^ (1 / 12 : ℝ) := h
      _ = ENNReal.ofReal ((C * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)
  calc ∫⁻ x, volume {u : I | IsNearRadial x.1 x.2 K ε u} ∂π
      ≤ ENNReal.ofReal (K / ε + 1) * ∫⁻ x, V x ^ (1 / 12 : ℝ) ∂π := hstep1
    _ ≤ ENNReal.ofReal (K / ε + 1) * (∫⁻ x, V x ∂π) ^ (1 / 12 : ℝ) := by
        gcongr
    _ ≤ ENNReal.ofReal (K / ε + 1) *
        ENNReal.ofReal ((C * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal ((K / ε + 1) * (C * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)) := by
        rw [ENNReal.ofReal_mul (by positivity)]

end BrownianMap

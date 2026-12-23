/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.ChainMeasurable
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Ancestral lines in a coded tree

For a continuous coding function on the unit interval, we study the ancestor relation, the time
of the ancestor at a given height, and the least label along an ancestral line. We prove
closedness and transitivity of the ancestor relation, continuity of the labels at heights,
lower semicontinuity and continuity of the least label, uniform convergence in time, and upper
semicontinuity of the mass of times with constrained labels and least labels.
-/

@[expose] public section

open MeasureTheory Filter Topology unitInterval
open BGW.ContinuumTrees.Coding

namespace BrownianMap

/-- In the tree coded by `g`, the time `s ≤ t` visits an ancestor (possibly the point itself) of the
point visited at time `t`: the function `g` stays at least `g s` on `[s, t]`. -/
def IsAncestorTime (g : C(I, ℝ)) (s t : I) : Prop := s ≤ t ∧ g s = intervalMin g s t

private theorem intervalMin_le_add (g g' : C(I, ℝ)) (s t : I) :
    intervalMin g s t ≤ intervalMin g' s t + dist g g' := by
  obtain ⟨r, hr, h⟩ := exists_intervalMin g' s t
  have h₁ := intervalMin_le g s t hr
  have h₂ := ContinuousMap.dist_apply_le_dist (f := g) (g := g') r
  rw [Real.dist_eq] at h₂
  have h₃ := (abs_le.1 h₂).2
  rw [h]
  linarith

private theorem abs_intervalMin_sub_le (g g' : C(I, ℝ)) (s t : I) :
    |intervalMin g s t - intervalMin g' s t| ≤ dist g g' := by
  have h₁ := intervalMin_le_add g g' s t
  have h₂ := dist_comm g g' ▸ intervalMin_le_add g' g s t
  simp only [abs_le]
  constructor <;> linarith

private theorem continuous_intervalMin_joint :
    Continuous fun p : C(I, ℝ) × I × I => intervalMin p.1 p.2.1 p.2.2 :=
  continuous_prod_of_continuous_lipschitzWith (fun p : C(I, ℝ) × I × I =>
    intervalMin p.1 p.2.1 p.2.2) 1 (fun g => continuous_intervalMin g) fun p =>
      LipschitzWith.of_dist_le_mul fun g g' => by
        simpa [Real.dist_eq] using abs_intervalMin_sub_le g g' p.1 p.2

private theorem continuous_eval_coding :
    Continuous fun p : C(I, ℝ) × I × I => p.1 p.2.1 :=
  continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- The limit of ancestors is an ancestor, also when the coding function varies. -/
theorem isClosed_isAncestorTime :
    IsClosed {p : C(I, ℝ) × I × I | IsAncestorTime p.1 p.2.1 p.2.2} := by
  have h1 : IsClosed {p : C(I, ℝ) × I × I | p.2.1 ≤ p.2.2} :=
    isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  have h2 : IsClosed {p : C(I, ℝ) × I × I | p.1 p.2.1 = intervalMin p.1 p.2.1 p.2.2} :=
    isClosed_eq continuous_eval_coding continuous_intervalMin_joint
  convert h1.inter h2 using 1
  ext p
  rfl

/-- Every time is an ancestor of itself. -/
theorem isAncestorTime_self (g : C(I, ℝ)) (t : I) : IsAncestorTime g t t := by
  simp [IsAncestorTime]

private theorem intervalMin_le_left_of_le {g : C(I, ℝ)} {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    intervalMin g r t ≤ intervalMin g r s := by
  obtain ⟨v, hv, hveq⟩ := exists_intervalMin g r s
  rw [hveq]
  apply intervalMin_le g r t
  rw [Set.uIcc_of_le hrs] at hv
  rw [Set.uIcc_of_le (hrs.trans hst)]
  exact ⟨hv.1, hv.2.trans hst⟩

private theorem intervalMin_le_right_of_le {g : C(I, ℝ)} {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    intervalMin g r t ≤ intervalMin g s t := by
  obtain ⟨v, hv, hveq⟩ := exists_intervalMin g s t
  rw [hveq]
  apply intervalMin_le g r t
  rw [Set.uIcc_of_le hst] at hv
  rw [Set.uIcc_of_le (hrs.trans hst)]
  exact ⟨hrs.trans hv.1, hv.2⟩

/-- The minimum over `[r, t]` is the smaller of the minima over `[r, s]` and `[s, t]`. -/
theorem intervalMin_eq_min {g : C(I, ℝ)} {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    intervalMin g r t = min (intervalMin g r s) (intervalMin g s t) := by
  apply le_antisymm
  · exact le_min (intervalMin_le_left_of_le hrs hst) (intervalMin_le_right_of_le hrs hst)
  · exact min_intervalMin_le g r s t

/-- The ancestor relation is transitive. -/
theorem IsAncestorTime.trans {g : C(I, ℝ)} {r s t : I} (h : IsAncestorTime g r s)
    (h' : IsAncestorTime g s t) : IsAncestorTime g r t := by
  refine ⟨h.1.trans h'.1, ?_⟩
  rw [intervalMin_eq_min h.1 h'.1]
  have hle : g r ≤ g s := by
    rw [h.2]
    exact intervalMin_le_right g r s
  rw [← h.2, ← h'.2, min_eq_left hle]

/-- The last time before `t` at which `g` is at most `r`; the time `0` if there is none.
For `0 ≤ r ≤ g t` and `g 0 = 0`, it codes the ancestor at height `r`. -/
noncomputable def ancestorTime (g : C(I, ℝ)) (t : I) (r : ℝ) : I :=
  sSup {u | u ≤ t ∧ g u ≤ r}

private theorem ancestorTime_mem {g : C(I, ℝ)} {t : I} {r : ℝ}
    (hne : ({u : I | u ≤ t ∧ g u ≤ r}).Nonempty) :
    ancestorTime g t r ≤ t ∧ g (ancestorTime g t r) ≤ r := by
  have hbdd : BddAbove {u : I | u ≤ t ∧ g u ≤ r} :=
    ⟨t, by rintro u ⟨hut, _⟩; exact hut⟩
  have hclosed : IsClosed {u : I | u ≤ t ∧ g u ≤ r} :=
    (isClosed_le continuous_id continuous_const).inter
      (isClosed_le g.continuous continuous_const)
  exact hclosed.csSup_mem hne hbdd

/-- The ancestor times of `t` are at most `t`. -/
theorem ancestorTime_le (g : C(I, ℝ)) (t : I) (r : ℝ) : ancestorTime g t r ≤ t := by
  rw [ancestorTime]
  by_cases h : ({u : I | u ≤ t ∧ g u ≤ r}).Nonempty
  · exact (ancestorTime_mem h).1
  · rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, csSup_empty]
    exact bot_le

/-- If `g t ≤ r`, the ancestor time at height `r` is `t`. -/
theorem ancestorTime_eq_self {g : C(I, ℝ)} {t : I} {r : ℝ} (h : g t ≤ r) :
    ancestorTime g t r = t := by
  apply le_antisymm (ancestorTime_le g t r)
  have hbdd : BddAbove {u : I | u ≤ t ∧ g u ≤ r} :=
    ⟨t, by rintro u ⟨hut, _⟩; exact hut⟩
  exact le_csSup hbdd ⟨le_rfl, h⟩

private theorem exists_gt_lt_sublevel {g : C(I, ℝ)} {u t : I} {r : ℝ}
    (hut : u < t) (hgu : g u < r) : ∃ v : I, u < v ∧ v ≤ t ∧ g v < r := by
  have hcont : ContinuousAt g u := g.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨ε, hε, hε'⟩ := hcont (r - g u) (sub_pos.mpr hgu)
  have hutr : (u : ℝ) < (t : ℝ) := hut
  have hpos : 0 < (t : ℝ) - (u : ℝ) := by linarith
  set δ : ℝ := min (ε / 2) ((t : ℝ) - (u : ℝ)) / 2 with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    have hmin : 0 < min (ε / 2) ((t : ℝ) - (u : ℝ)) :=
      lt_min (half_pos hε) hpos
    linarith
  have hm : min (ε / 2) ((t : ℝ) - (u : ℝ)) ≤ (t : ℝ) - (u : ℝ) := min_le_right _ _
  have hδ_t : δ < (t : ℝ) - (u : ℝ) := by rw [hδdef]; linarith
  have hδ_eps : δ ≤ ε / 2 := by
    rw [hδdef]; have := min_le_left (ε / 2) ((t : ℝ) - (u : ℝ)); linarith
  have hc_ge : 0 ≤ (u : ℝ) + δ := by
    have : (0 : ℝ) ≤ (u : ℝ) := u.2.1
    linarith
  have hc_le1 : (u : ℝ) + δ ≤ 1 := by
    have h2 : (t : ℝ) ≤ 1 := t.2.2
    linarith
  let v : I := ⟨(u : ℝ) + δ, hc_ge, hc_le1⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · change (u : ℝ) < (u : ℝ) + δ
    linarith
  · change (u : ℝ) + δ ≤ (t : ℝ)
    linarith
  · have hdist : dist v u < ε := by
      change dist ((u : ℝ) + δ) (u : ℝ) < ε
      rw [Real.dist_eq, abs_of_pos (by linarith : 0 < (u : ℝ) + δ - (u : ℝ))]
      linarith
    have h := hε' hdist
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).2
    linarith

private theorem ancestorTime_gt_sublevel {g : C(I, ℝ)} {t : I} {r : ℝ}
    (hne : ({u : I | u ≤ t ∧ g u ≤ r}).Nonempty) :
    g t ≤ r ∨ g (ancestorTime g t r) = r := by
  by_cases hgt : g t ≤ r
  · exact Or.inl hgt
  · right
    have hgt' : r < g t := lt_of_not_ge hgt
    have hmem := ancestorTime_mem hne
    apply le_antisymm hmem.2
    by_contra hlt
    have hlt' : g (ancestorTime g t r) < r := lt_of_not_ge hlt
    have hut : ancestorTime g t r < t := lt_of_le_of_ne hmem.1 (by
      intro heq
      rw [heq] at hlt'
      linarith)
    obtain ⟨v, huv, hvt, hgv⟩ := exists_gt_lt_sublevel hut hlt'
    have hbdd : BddAbove {u : I | u ≤ t ∧ g u ≤ r} :=
      ⟨t, by rintro u ⟨hut, _⟩; exact hut⟩
    have hle : v ≤ ancestorTime g t r :=
      le_csSup hbdd ⟨hvt, hgv.le⟩
    exact (not_le.mpr huv) hle

/-- Under `g 0 = 0` and `0 ≤ r ≤ g t`, the ancestor time at height `r` has height `r`. -/
theorem apply_ancestorTime {g : C(I, ℝ)} (h0 : g 0 = 0) {t : I} {r : ℝ} (hr : 0 ≤ r)
    (hrt : r ≤ g t) : g (ancestorTime g t r) = r := by
  have h0' : (0 : I) ≤ t := bot_le
  have hne : ({u : I | u ≤ t ∧ g u ≤ r}).Nonempty :=
    ⟨0, h0', by rw [h0]; exact hr⟩
  rcases ancestorTime_gt_sublevel hne with h | h
  · have heq : ancestorTime g t r = t := ancestorTime_eq_self h
    rw [heq]
    exact le_antisymm h hrt
  · exact h

private theorem isAncestorTime_ancestorTime_of_le {g : C(I, ℝ)} {r : ℝ} (h0 : g 0 ≤ r) (t : I) :
    IsAncestorTime g (ancestorTime g t r) t := by
  have hne : ({u : I | u ≤ t ∧ g u ≤ r}).Nonempty := ⟨0, bot_le, h0⟩
  have hmem := ancestorTime_mem hne
  refine ⟨hmem.1, ?_⟩
  rcases ancestorTime_gt_sublevel hne with hgt | hur
  · rw [ancestorTime_eq_self hgt]
    simp
  · have hge : ∀ v ∈ Set.uIcc (ancestorTime g t r) t, r ≤ g v := by
      intro v hv
      rw [Set.uIcc_of_le hmem.1] at hv
      by_contra hnot
      have hlt : g v < r := lt_of_not_ge hnot
      have hvu : ancestorTime g t r < v := lt_of_le_of_ne hv.1 (by
        intro heq
        rw [← heq, hur] at hlt
        exact lt_irrefl r hlt)
      have hbdd : BddAbove {u : I | u ≤ t ∧ g u ≤ r} :=
        ⟨t, by rintro u ⟨hut, _⟩; exact hut⟩
      have hle : v ≤ ancestorTime g t r :=
        le_csSup hbdd ⟨hv.2, hlt.le⟩
      exact (not_le.mpr hvu) hle
    apply le_antisymm
    · rw [hur]
      exact le_intervalMin g (ancestorTime g t r) t hge
    · exact intervalMin_le_left g (ancestorTime g t r) t

/-- Under `g 0 = 0` and `0 ≤ r`, the ancestor time at height `r` is an ancestor of `t`. -/
theorem isAncestorTime_ancestorTime {g : C(I, ℝ)} (h0 : g 0 = 0) (t : I) {r : ℝ} (hr : 0 ≤ r) :
    IsAncestorTime g (ancestorTime g t r) t := by
  apply isAncestorTime_ancestorTime_of_le
  rw [h0]
  exact hr

/-- An ancestor is determined by its height. -/
theorem IsAncestorTime.codingDist_ancestorTime {g : C(I, ℝ)} {s t : I} (h : IsAncestorTime g s t) :
    codingDist g s (ancestorTime g t (g s)) = 0 := by
  set u := ancestorTime g t (g s)
  have hne : ({v : I | v ≤ t ∧ g v ≤ g s}).Nonempty := ⟨s, h.1, le_rfl⟩
  have hmem := ancestorTime_mem hne
  have hsu : s ≤ u := by
    have hbdd : BddAbove {v : I | v ≤ t ∧ g v ≤ g s} :=
      ⟨t, by rintro v ⟨hvt, _⟩; exact hvt⟩
    exact le_csSup hbdd ⟨h.1, le_rfl⟩
  have hge : ∀ v ∈ Set.uIcc s t, g s ≤ g v := by
    intro v hv
    rw [h.2]
    exact intervalMin_le g s t hv
  have hgu : g u = g s := by
    apply le_antisymm hmem.2
    have hu_mem : u ∈ Set.uIcc s t := by
      rw [Set.uIcc_of_le h.1]
      exact ⟨hsu, hmem.1⟩
    exact hge u hu_mem
  have hmin : intervalMin g s u = g s := by
    apply le_antisymm (intervalMin_le_left g s u)
    apply le_intervalMin g s u
    intro v hv
    have hv' : v ∈ Set.uIcc s t := by
      rw [Set.uIcc_of_le hsu] at hv
      rw [Set.uIcc_of_le h.1]
      exact ⟨hv.1, hv.2.trans hmem.1⟩
    exact hge v hv'
  dsimp [codingDist]
  rw [hgu, hmin]
  ring

private theorem tendsto_apply {z : ℕ → C(I, ℝ)} {u : ℕ → I} {z₀ : C(I, ℝ)} {u₀ : I}
    (hz : Tendsto z atTop (𝓝 z₀)) (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun k => z k (u k)) atTop (𝓝 (z₀ u₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hz ⊢
  have h2 : Tendsto (fun k => z₀ (u k)) atTop (𝓝 (z₀ u₀)) :=
    (z₀.continuous.tendsto u₀).comp hu
  have hdist2 : Tendsto (fun k => dist (z₀ (u k)) (z₀ u₀)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp h2
  have hsum : Tendsto (fun k => dist (z k) z₀ + dist (z₀ (u k)) (z₀ u₀)) atTop (𝓝 0) := by
    simpa using hz.add hdist2
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsum
  calc dist (z k (u k)) (z₀ u₀)
      ≤ dist (z k (u k)) (z₀ (u k)) + dist (z₀ (u k)) (z₀ u₀) := dist_triangle _ _ _
    _ ≤ dist (z k) z₀ + dist (z₀ (u k)) (z₀ u₀) := by
        gcongr
        exact ContinuousMap.dist_apply_le_dist (u k)

private theorem tendsto_apply_const {z : ℕ → C(I, ℝ)} {z₀ : C(I, ℝ)} {v : I}
    (hz : Tendsto z atTop (𝓝 z₀)) : Tendsto (fun k => z k v) atTop (𝓝 (z₀ v)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hz ⊢
  exact squeeze_zero (fun k => dist_nonneg)
    (fun k => ContinuousMap.dist_apply_le_dist v) hz

/-- After the ancestor time of `t` at height `r`, the function is above `r` until `t`. -/
theorem lt_apply_of_ancestorTime_lt {g : C(I, ℝ)} {t : I} {r : ℝ} {v : I}
    (huv : ancestorTime g t r < v) (hvt : v ≤ t) : r < g v := by
  by_contra hnot
  have hgv : g v ≤ r := le_of_not_gt hnot
  have hbdd : BddAbove {u : I | u ≤ t ∧ g u ≤ r} :=
    ⟨t, by rintro u ⟨hut, _⟩; exact hut⟩
  have hle : v ≤ ancestorTime g t r := le_csSup hbdd ⟨hvt, hgv⟩
  exact (not_le.mpr huv) hle

/-- Two times have the same ancestor times at every height below the minimum of the function between
them. -/
theorem ancestorTime_eq_of_lt {g : C(I, ℝ)} {s t : I} {r : ℝ} (hr : r < intervalMin g s t) :
    ancestorTime g s r = ancestorTime g t r := by
  have h : ∀ u ∈ Set.uIcc s t, ¬ g u ≤ r := fun u hu hle =>
    not_lt_of_ge ((intervalMin_le g s t hu).trans hle) hr
  unfold ancestorTime
  congr 1
  ext u
  constructor
  · rintro ⟨hu, hgu⟩
    refine ⟨?_, hgu⟩
    by_contra hu'
    exact h u (Set.mem_uIcc.2 (Or.inr ⟨le_of_not_ge hu', hu⟩)) hgu
  · rintro ⟨hu, hgu⟩
    refine ⟨?_, hgu⟩
    by_contra hu'
    exact h u (Set.mem_uIcc.2 (Or.inl ⟨le_of_not_ge hu', hu⟩)) hgu

/-- The labels on the ancestral lines, as a function of the coding function, the labels, the time
and the height, are continuous at each code whose labels are constant on the fibres.
The neighbouring codes are arbitrary. -/
theorem continuousAt_apply_ancestorTime {g z : C(I, ℝ)} (h0 : g 0 = 0)
    (hnonneg : ∀ t, 0 ≤ g t)
    (hz : ∀ s t, codingDist g s t = 0 → z s = z t) (t : I) {r : ℝ} (hr : 0 ≤ r) :
    ContinuousAt (fun p : C(I, ℝ) × C(I, ℝ) × I × ℝ => p.2.1 (ancestorTime p.1 p.2.2.1 p.2.2.2))
      (g, z, t, r) := by
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro q hq
  refine Filter.tendsto_of_subseq_tendsto ?_
  intro ns hns
  let q' : ℕ → C(I, ℝ) × C(I, ℝ) × I × ℝ := fun k => q (ns k)
  have hq' : Tendsto q' atTop (𝓝 (g, z, t, r)) := hq.comp hns
  obtain ⟨u, φ, hφ, hφlim⟩ := CompactSpace.tendsto_subseq
    (fun k => ancestorTime (q' k).1 (q' k).2.2.1 (q' k).2.2.2)
  refine ⟨φ, ?_⟩
  let rseq : ℕ → C(I, ℝ) × C(I, ℝ) × I × ℝ := fun k => q' (φ k)
  have hq'' : Tendsto rseq atTop (𝓝 (g, z, t, r)) := hq'.comp hφ.tendsto_atTop
  have hg_seq : Tendsto (fun k => (rseq k).1) atTop (𝓝 g) :=
    (continuous_fst.tendsto (g, z, t, r)).comp hq''
  have hz_seq : Tendsto (fun k => (rseq k).2.1) atTop (𝓝 z) :=
    ((continuous_fst.comp continuous_snd).tendsto (g, z, t, r)).comp hq''
  have ht_seq : Tendsto (fun k => (rseq k).2.2.1) atTop (𝓝 t) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto
      (g, z, t, r)).comp hq''
  have hr_seq : Tendsto (fun k => (rseq k).2.2.2) atTop (𝓝 r) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto
      (g, z, t, r)).comp hq''
  have hu_seq : Tendsto
      (fun k => ancestorTime (rseq k).1 (rseq k).2.2.1 (rseq k).2.2.2) atTop (𝓝 u) := hφlim
  have hgu_seq : Tendsto
      (fun k => (rseq k).1 (ancestorTime (rseq k).1 (rseq k).2.2.1 (rseq k).2.2.2))
      atTop (𝓝 (g u)) := tendsto_apply hg_seq hu_seq
  have hz_u_seq : Tendsto
      (fun k => (rseq k).2.1 (ancestorTime (rseq k).1 (rseq k).2.2.1 (rseq k).2.2.2))
      atTop (𝓝 (z u)) := tendsto_apply hz_seq hu_seq
  have hgur : g u ≤ r := by
    by_contra hnot
    have hlt : r < g u := lt_of_not_ge hnot
    have hev : ∀ᶠ k in atTop, (rseq k).2.2.2 < (rseq k).1
        (ancestorTime (rseq k).1 (rseq k).2.2.1 (rseq k).2.2.2) :=
      hr_seq.eventually_lt hgu_seq hlt
    have hempty : ∀ᶠ k in atTop,
        ancestorTime (rseq k).1 (rseq k).2.2.1 (rseq k).2.2.2 = 0 := by
      filter_upwards [hev] with k hk
      by_contra hne0
      have hne : ({v : I | v ≤ (rseq k).2.2.1 ∧
          (rseq k).1 v ≤ (rseq k).2.2.2}).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        exact hne0 (by rw [ancestorTime, h, csSup_empty]; exact bot_eq_zero)
      have hmem := ancestorTime_mem hne
      exact (not_lt_of_ge hmem.2) hk
    have hconst_tendsto : Tendsto (fun _ : ℕ => (0 : I)) atTop (𝓝 u) :=
      Tendsto.congr' hempty hu_seq
    have hu0 : u = 0 := tendsto_nhds_unique hconst_tendsto tendsto_const_nhds
    have hgu0 : g u = 0 := by rw [hu0, h0]
    have h0nonneg : 0 ≤ g 0 := hnonneg 0
    linarith
  have hu_le_t : u ≤ t :=
    le_of_tendsto_of_tendsto hu_seq ht_seq
      (Eventually.of_forall fun k => ancestorTime_le _ _ _)
  have huS : u ∈ {v : I | v ≤ t ∧ g v ≤ r} := ⟨hu_le_t, hgur⟩
  have hneS : ({v : I | v ≤ t ∧ g v ≤ r}).Nonempty := ⟨u, huS⟩
  have hu_star_mem := ancestorTime_mem hneS
  have hu_le_ustar : u ≤ ancestorTime g t r := by
    have hbdd : BddAbove {v : I | v ≤ t ∧ g v ≤ r} :=
      ⟨t, by rintro v ⟨hvt, _⟩; exact hvt⟩
    exact le_csSup hbdd huS
  have hzu : z u = z (ancestorTime g t r) := by
    by_cases hlt : u < ancestorTime g t r
    · have hut : u < t := lt_of_lt_of_le hlt hu_star_mem.1
      have hIoo : Set.Ioo u t ⊆ {v : I | r ≤ g v} := by
        intro v hv
        have hu_ev : ∀ᶠ k in atTop,
            ancestorTime (rseq k).1 (rseq k).2.2.1 (rseq k).2.2.2 < v :=
          (tendsto_order.mp hu_seq).2 v hv.1
        have ht_ev : ∀ᶠ k in atTop, v < (rseq k).2.2.1 :=
          (tendsto_order.mp ht_seq).1 v hv.2
        have hgt_ev : ∀ᶠ k in atTop,
            (rseq k).2.2.2 < (rseq k).1 v := by
          filter_upwards [hu_ev, ht_ev] with k h1 h2
          exact lt_apply_of_ancestorTime_lt h1 (le_of_lt h2)
        exact le_of_tendsto_of_tendsto hr_seq (tendsto_apply_const hg_seq)
          (hgt_ev.mono fun k hk => hk.le)
      have hIcc : ∀ v ∈ Set.Icc u t, r ≤ g v := by
        have hclosed : IsClosed {v : I | r ≤ g v} :=
          isClosed_le continuous_const g.continuous
        intro v hv
        have hv' : v ∈ closure (Set.Ioo u t) := by
          rw [closure_Ioo (ne_of_lt hut)]
          exact hv
        exact hclosed.closure_subset_iff.mpr hIoo hv'
      have hu_ge : r ≤ g u := hIcc u ⟨le_rfl, hut.le⟩
      have hgu : g u = r := le_antisymm hgur hu_ge
      have hu_star_ge : r ≤ g (ancestorTime g t r) :=
        hIcc (ancestorTime g t r) ⟨hu_le_ustar, hu_star_mem.1⟩
      have hgu_star : g (ancestorTime g t r) = r :=
        le_antisymm hu_star_mem.2 hu_star_ge
      have hanc : IsAncestorTime g u (ancestorTime g t r) := by
        refine ⟨hu_le_ustar, ?_⟩
        have hmin_ge : r ≤ intervalMin g u (ancestorTime g t r) := by
          apply le_intervalMin g u (ancestorTime g t r)
          intro v hv
          rw [Set.uIcc_of_le hu_le_ustar] at hv
          exact hIcc v ⟨hv.1, hv.2.trans hu_star_mem.1⟩
        apply le_antisymm
        · rw [hgu]
          exact hmin_ge
        · exact intervalMin_le_left g u (ancestorTime g t r)
      have hcd : codingDist g u (ancestorTime g t r) = 0 := by
        dsimp [codingDist]
        rw [← hanc.2, hgu, hgu_star]
        ring
      exact hz u (ancestorTime g t r) hcd
    · have heq : u = ancestorTime g t r :=
        le_antisymm hu_le_ustar (le_of_not_gt hlt)
      rw [heq]
  change Tendsto (fun k => (rseq k).2.1
    (ancestorTime (rseq k).1 (rseq k).2.2.1 (rseq k).2.2.2))
    atTop (𝓝 (z (ancestorTime g t r)))
  simpa [hzu] using hz_u_seq

/-- The least label on the ancestral line of the point visited at time `t`. -/
noncomputable def lineMin (g z : C(I, ℝ)) (t : I) : ℝ := sInf (z '' {s | IsAncestorTime g s t})

private theorem isClosed_ancestors (g : C(I, ℝ)) (t : I) :
    IsClosed {s : I | IsAncestorTime g s t} := by
  have hcont : Continuous fun s : I => ((g, (s, t)) : C(I, ℝ) × I × I) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  exact isClosed_isAncestorTime.preimage hcont

private theorem isCompact_ancestors (g : C(I, ℝ)) (t : I) :
    IsCompact {s : I | IsAncestorTime g s t} := (isClosed_ancestors g t).isCompact

private theorem ancestors_nonempty (g : C(I, ℝ)) (t : I) :
    ({s : I | IsAncestorTime g s t}).Nonempty := ⟨t, isAncestorTime_self g t⟩

/-- The least label on an ancestral line is attained. -/
theorem exists_lineMin_eq (g z : C(I, ℝ)) (t : I) :
    ∃ s, IsAncestorTime g s t ∧ z s = lineMin g z t := by
  obtain ⟨s, hs, hseq⟩ := (isCompact_ancestors g t).exists_sInf_image_eq
    (ancestors_nonempty g t) z.continuous.continuousOn
  exact ⟨s, hs, hseq.symm⟩

/-- The least label on an ancestral line is at most the label of any ancestor. -/
theorem lineMin_le {g z : C(I, ℝ)} {s t : I} (h : IsAncestorTime g s t) :
    lineMin g z t ≤ z s := by
  have hbdd : BddBelow (z '' {u : I | IsAncestorTime g u t}) :=
    ((isCompact_ancestors g t).image_of_continuousOn z.continuous.continuousOn).bddBelow
  exact csInf_le hbdd ⟨s, h, rfl⟩

private theorem lineMin_eq_of_codingDist_of_le {g z : C(I, ℝ)}
    (hz : ∀ s t, codingDist g s t = 0 → z s = z t) {s t : I} (hst : s ≤ t)
    (h : codingDist g s t = 0) : lineMin g z s = lineMin g z t := by
  have hm_le_s : intervalMin g s t ≤ g s := intervalMin_le_left g s t
  have hm_le_t : intervalMin g s t ≤ g t := intervalMin_le_right g s t
  have hs_eq : g s = intervalMin g s t := by
    dsimp [codingDist] at h
    linarith
  have ht_eq : g t = intervalMin g s t := by
    dsimp [codingDist] at h
    linarith
  have hge_st : ∀ v ∈ Set.uIcc s t, g s ≤ g v := by
    intro v hv
    rw [hs_eq]
    exact intervalMin_le g s t hv
  have hsub1 : z '' {r : I | IsAncestorTime g r s} ⊆
      z '' {r : I | IsAncestorTime g r t} := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨r, ⟨hr.1.trans hst, ?_⟩, rfl⟩
    apply le_antisymm
    · apply le_intervalMin g r t
      intro v hv
      rw [Set.uIcc_of_le (hr.1.trans hst)] at hv
      by_cases hvs : v ≤ s
      · rw [hr.2]
        exact intervalMin_le g r s (by
          rw [Set.uIcc_of_le hr.1]
          exact ⟨hv.1, hvs⟩)
      · have hsv : s ≤ v := le_of_not_ge hvs
        have hv_st : v ∈ Set.uIcc s t := by
          rw [Set.uIcc_of_le hst]
          exact ⟨hsv, hv.2⟩
        have hgr_le_gs : g r ≤ g s := by
          rw [hr.2]
          exact intervalMin_le_right g r s
        exact hgr_le_gs.trans (hge_st v hv_st)
    · exact intervalMin_le_left g r t
  have hsub2 : z '' {r : I | IsAncestorTime g r t} ⊆
      z '' {r : I | IsAncestorTime g r s} := by
    rintro _ ⟨r, hr, rfl⟩
    by_cases hrs : r ≤ s
    · refine ⟨r, ⟨hrs, ?_⟩, rfl⟩
      apply le_antisymm
      · apply le_intervalMin g r s
        intro v hv
        rw [Set.uIcc_of_le hrs] at hv
        have hv' : v ∈ Set.uIcc r t := by
          rw [Set.uIcc_of_le (hrs.trans hst)]
          exact ⟨hv.1, hv.2.trans hst⟩
        rw [hr.2]
        exact intervalMin_le g r t hv'
      · exact intervalMin_le_left g r s
    · have hsr : s < r := lt_of_not_ge hrs
      have hsr_le : s ≤ r := hsr.le
      have hge_sr : ∀ v ∈ Set.Icc s r, g s ≤ g v := by
        intro v hv
        exact hge_st v (by
          rw [Set.uIcc_of_le hst]
          exact ⟨hv.1, hv.2.trans hr.1⟩)
      have hgr_ge : g s ≤ g r := hge_sr r ⟨hsr_le, le_rfl⟩
      have hgs_eq_gt : g s = g t := hs_eq.trans ht_eq.symm
      have hgr_le : g r ≤ g s := by
        rw [hr.2, hgs_eq_gt]
        exact intervalMin_le_right g r t
      have hgr_eq : g r = g s := le_antisymm hgr_le hgr_ge
      have hmin : intervalMin g s r = g s := by
        apply le_antisymm (intervalMin_le_left g s r)
        apply le_intervalMin g s r
        intro v hv
        rw [Set.uIcc_of_le hsr_le] at hv
        exact hge_sr v hv
      have hcd_sr : codingDist g s r = 0 := by
        dsimp [codingDist]
        rw [hgr_eq, hmin]
        ring
      refine ⟨s, isAncestorTime_self g s, ?_⟩
      exact hz s r hcd_sr
  have hbdd_s : BddBelow (z '' {r : I | IsAncestorTime g r s}) :=
    ((isCompact_ancestors g s).image_of_continuousOn z.continuous.continuousOn).bddBelow
  have hbdd_t : BddBelow (z '' {r : I | IsAncestorTime g r t}) :=
    ((isCompact_ancestors g t).image_of_continuousOn z.continuous.continuousOn).bddBelow
  apply le_antisymm
  · change sInf (z '' {r : I | IsAncestorTime g r s}) ≤
      sInf (z '' {r : I | IsAncestorTime g r t})
    apply le_csInf ((ancestors_nonempty g t).image z)
    intro b hb
    exact csInf_le hbdd_s (hsub2 hb)
  · change sInf (z '' {r : I | IsAncestorTime g r t}) ≤
      sInf (z '' {r : I | IsAncestorTime g r s})
    apply le_csInf ((ancestors_nonempty g s).image z)
    intro b hb
    exact csInf_le hbdd_t (hsub1 hb)

/-- The least label on an ancestral line depends only on the coded point. -/
theorem lineMin_eq_of_codingDist {g z : C(I, ℝ)}
    (hz : ∀ s t, codingDist g s t = 0 → z s = z t) {s t : I}
    (h : codingDist g s t = 0) : lineMin g z s = lineMin g z t := by
  rcases le_total s t with hst | hts
  · exact lineMin_eq_of_codingDist_of_le hz hst h
  · have h' : codingDist g t s = 0 := by rwa [codingDist_comm]
    exact (lineMin_eq_of_codingDist_of_le hz hts h').symm

/-- The least label on an ancestral line is the infimum over its heights. -/
theorem lineMin_eq_sInf_image {g z : C(I, ℝ)} (h0 : g 0 = 0)
    (hnonneg : ∀ t, 0 ≤ g t) (hz : ∀ s t, codingDist g s t = 0 → z s = z t) (t : I) :
    lineMin g z t = sInf ((fun r => z (ancestorTime g t r)) '' Set.Icc 0 (g t)) := by
  have hset : z '' {s : I | IsAncestorTime g s t} =
      (fun r => z (ancestorTime g t r)) '' Set.Icc 0 (g t) := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hgs_ge : 0 ≤ g s := hnonneg s
      have hgs_le : g s ≤ g t := by
        rw [hs.2]
        exact intervalMin_le_right g s t
      refine ⟨g s, ⟨hgs_ge, hgs_le⟩, ?_⟩
      exact (hz s (ancestorTime g t (g s)) hs.codingDist_ancestorTime).symm
    · rintro ⟨r, hr, rfl⟩
      exact ⟨ancestorTime g t r, isAncestorTime_ancestorTime h0 t hr.1, rfl⟩
  change sInf (z '' {s : I | IsAncestorTime g s t}) = _
  rw [hset]

/-- The least label on an ancestral line is lower semicontinuous. -/
theorem lowerSemicontinuous_lineMin :
    LowerSemicontinuous fun p : C(I, ℝ) × C(I, ℝ) × I => lineMin p.1 p.2.1 p.2.2 := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  let C : Set ((C(I, ℝ) × C(I, ℝ) × I) × I) :=
    {q | IsAncestorTime q.1.1 q.2 q.1.2.2 ∧ q.1.2.1 q.2 ≤ a}
  have hC : IsClosed C := by
    have hAnc_cont : Continuous fun q : (C(I, ℝ) × C(I, ℝ) × I) × I =>
        ((q.1.1, (q.2, q.1.2.2)) : C(I, ℝ) × I × I) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    have hz_cont : Continuous fun q : (C(I, ℝ) × C(I, ℝ) × I) × I => q.1.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    have h1 : IsClosed {q : (C(I, ℝ) × C(I, ℝ) × I) × I |
        IsAncestorTime q.1.1 q.2 q.1.2.2} :=
      isClosed_isAncestorTime.preimage hAnc_cont
    have h2 : IsClosed {q : (C(I, ℝ) × C(I, ℝ) × I) × I | q.1.2.1 q.2 ≤ a} :=
      isClosed_le (continuous_eval.comp (hz_cont.prodMk continuous_snd)) continuous_const
    convert h1.inter h2 using 1
    ext q
    rfl
  have hproj : IsClosed (Prod.fst '' C) := isClosedMap_fst_of_compactSpace C hC
  convert hproj using 1
  ext p
  constructor
  · intro hp
    obtain ⟨s, hs, hzs⟩ := exists_lineMin_eq p.1 p.2.1 p.2.2
    exact ⟨(p, s), ⟨hs, by rw [hzs]; exact hp⟩, rfl⟩
  · rintro ⟨⟨q, s⟩, ⟨hs, hle⟩, rfl⟩
    exact (lineMin_le hs).trans hle

/-- The least label on the ancestral line is continuous at each code whose labels are constant
on the fibres. -/
theorem continuousAt_lineMin {g z : C(I, ℝ)} (h0 : g 0 = 0) (hnonneg : ∀ t, 0 ≤ g t)
    (hz : ∀ s t, codingDist g s t = 0 → z s = z t) (t : I) :
    ContinuousAt (fun p : C(I, ℝ) × C(I, ℝ) × I => lineMin p.1 p.2.1 p.2.2) (g, z, t) := by
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    have hlower : LowerSemicontinuousAt
        (fun p : C(I, ℝ) × C(I, ℝ) × I => lineMin p.1 p.2.1 p.2.2) (g, z, t) :=
      lowerSemicontinuous_lineMin.lowerSemicontinuousAt (g, z, t)
    exact (lowerSemicontinuousAt_iff.mp hlower) a ha
  · intro a ha
    obtain ⟨s, hs, hzs⟩ := exists_lineMin_eq g z t
    have hρ_le : g s ≤ g t := by
      rw [hs.2]
      exact intervalMin_le_right g s t
    have hρ_nonneg : 0 ≤ g s := hnonneg s
    by_cases hρ_eq : g s = g t
    · have hcd : codingDist g s t = 0 := by
        have hmin : intervalMin g s t = g t := hs.2.symm.trans hρ_eq
        dsimp [codingDist]
        rw [hρ_eq, hmin]
        ring
      have hzt : z t = lineMin g z t :=
        (hz s t hcd).symm.trans hzs
      have hev_cont : ContinuousAt (fun p : C(I, ℝ) × C(I, ℝ) × I => p.2.1 p.2.2)
          (g, z, t) := by
        have hmap : Continuous fun p : C(I, ℝ) × C(I, ℝ) × I => (p.2.1, p.2.2) :=
          (continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)
        exact (continuous_eval.comp hmap).continuousAt
      have hev : ∀ᶠ p in 𝓝 (g, z, t), p.2.1 p.2.2 < a := by
        have := hev_cont.tendsto.eventually (Iio_mem_nhds (by rw [hzt]; exact ha))
        simpa using this
      filter_upwards [hev] with p hp
      exact (lineMin_le (isAncestorTime_self p.1 p.2.2)).trans_lt hp
    · have hρ_lt : g s < g t := lt_of_le_of_ne hρ_le hρ_eq
      have hF_cont : ContinuousAt (fun p : C(I, ℝ) × C(I, ℝ) × I × ℝ =>
          p.2.1 (ancestorTime p.1 p.2.2.1 p.2.2.2)) (g, z, t, g s) :=
        continuousAt_apply_ancestorTime h0 hnonneg hz t hρ_nonneg
      have hf_cont : ContinuousAt (fun r' : ℝ => z (ancestorTime g t r')) (g s) := by
        have hmap : Continuous fun r' : ℝ =>
            ((g, (z, (t, r'))) : C(I, ℝ) × C(I, ℝ) × I × ℝ) :=
          continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))
        exact ContinuousAt.comp' (f := fun r' : ℝ =>
            ((g, (z, (t, r'))) : C(I, ℝ) × C(I, ℝ) × I × ℝ))
          (g := fun p : C(I, ℝ) × C(I, ℝ) × I × ℝ =>
            p.2.1 (ancestorTime p.1 p.2.2.1 p.2.2.2))
          hF_cont hmap.continuousAt
      have hval : z (ancestorTime g t (g s)) = lineMin g z t := by
        rw [← hzs]
        exact (hz s (ancestorTime g t (g s)) hs.codingDist_ancestorTime).symm
      have hev_r : ∀ᶠ r' in 𝓝[>] (g s),
          g s < r' ∧ r' < g t ∧ z (ancestorTime g t r') < a := by
        have h1 : ∀ᶠ r' in 𝓝 (g s), z (ancestorTime g t r') < a :=
          hf_cont.tendsto.eventually (Iio_mem_nhds (by rw [hval]; exact ha))
        have h2 : ∀ᶠ r' in 𝓝[>] (g s), g s < r' := self_mem_nhdsWithin
        have h3 : ∀ᶠ r' in 𝓝[>] (g s), r' < g t :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ_lt)
        filter_upwards [h2, h3, h1.filter_mono nhdsWithin_le_nhds] with r' h2 h3 h1
        exact ⟨h2, h3, h1⟩
      obtain ⟨r', hρr', hr'gt, hfr'a⟩ := hev_r.exists
      have hcont_map : Continuous fun p : C(I, ℝ) × C(I, ℝ) × I =>
          ((p.1, (p.2.1, (p.2.2, r'))) : C(I, ℝ) × C(I, ℝ) × I × ℝ) :=
        continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).prodMk continuous_const))
      have hF_r'_cont : ContinuousAt (fun p : C(I, ℝ) × C(I, ℝ) × I × ℝ =>
          p.2.1 (ancestorTime p.1 p.2.2.1 p.2.2.2)) (g, z, t, r') :=
        continuousAt_apply_ancestorTime h0 hnonneg hz t
          (hρ_nonneg.trans hρr'.le)
      have hcomp : ContinuousAt (fun p : C(I, ℝ) × C(I, ℝ) × I =>
          p.2.1 (ancestorTime p.1 p.2.2 r')) (g, z, t) :=
        ContinuousAt.comp' (f := fun p : C(I, ℝ) × C(I, ℝ) × I =>
            ((p.1, (p.2.1, (p.2.2, r'))) : C(I, ℝ) × C(I, ℝ) × I × ℝ))
          (g := fun p : C(I, ℝ) × C(I, ℝ) × I × ℝ =>
            p.2.1 (ancestorTime p.1 p.2.2.1 p.2.2.2))
          hF_r'_cont hcont_map.continuousAt
      have hev_val : ∀ᶠ p in 𝓝 (g, z, t),
          p.2.1 (ancestorTime p.1 p.2.2 r') < a := by
        have := hcomp.tendsto.eventually (Iio_mem_nhds hfr'a)
        simpa using this
      have hg0_cont : Continuous fun p : C(I, ℝ) × C(I, ℝ) × I => p.1 0 :=
        continuous_eval.comp (continuous_fst.prodMk continuous_const)
      have hg0_ev : ∀ᶠ p in 𝓝 (g, z, t), p.1 0 < r' :=
        hg0_cont.continuousAt.tendsto.eventually
          (Iio_mem_nhds (by rw [h0]; exact lt_of_le_of_lt hρ_nonneg hρr'))
      have hgt_cont : Continuous fun p : C(I, ℝ) × C(I, ℝ) × I => p.1 p.2.2 :=
        continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      have hgt_ev : ∀ᶠ p in 𝓝 (g, z, t), r' < p.1 p.2.2 :=
        hgt_cont.continuousAt.tendsto.eventually (Ioi_mem_nhds hr'gt)
      filter_upwards [hev_val, hg0_ev, hgt_ev] with p hpval hp0 hpt
      have hanc : IsAncestorTime p.1 (ancestorTime p.1 p.2.2 r') p.2.2 :=
        isAncestorTime_ancestorTime_of_le hp0.le p.2.2
      exact (lineMin_le hanc).trans_lt hpval

private theorem continuous_lineMin_fixed {g z : C(I, ℝ)} (h0 : g 0 = 0)
    (hnonneg : ∀ t, 0 ≤ g t) (hz : ∀ s t, codingDist g s t = 0 → z s = z t) :
    Continuous fun t : I => lineMin g z t := by
  rw [continuous_iff_continuousAt]
  intro t
  have h := continuousAt_lineMin h0 hnonneg hz t
  exact ContinuousAt.comp' (f := fun t : I =>
      ((g, (z, t)) : C(I, ℝ) × C(I, ℝ) × I))
    (g := fun p : C(I, ℝ) × C(I, ℝ) × I => lineMin p.1 p.2.1 p.2.2)
    h (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt

/-- The convergence of the least labels is uniform in time. -/
theorem eventually_forall_abs_lineMin_sub_lt {g z : C(I, ℝ)} (h0 : g 0 = 0)
    (hnonneg : ∀ t, 0 ≤ g t) (hz : ∀ s t, codingDist g s t = 0 → z s = z t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : C(I, ℝ) × C(I, ℝ) in 𝓝 (g, z),
      ∀ t, |lineMin p.1 p.2 t - lineMin g z t| < ε := by
  classical
  have hL_cont : Continuous fun t : I => lineMin g z t :=
    continuous_lineMin_fixed h0 hnonneg hz
  have hL_uc : UniformContinuous fun t : I => lineMin g z t :=
    CompactSpace.uniformContinuous_of_continuous hL_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hL_uc (ε / 2) (half_pos hε)
  have hcont_t : ∀ t : I, ∃ r > 0, ∀ p : C(I, ℝ) × C(I, ℝ) × I,
      dist p (g, z, t) < r →
        dist (lineMin p.1 p.2.1 p.2.2) (lineMin g z t) < ε / 2 := by
    intro t
    have h := continuousAt_lineMin h0 hnonneg hz t
    rw [Metric.continuousAt_iff] at h
    obtain ⟨r, hr, hball⟩ := h (ε / 2) (half_pos hε)
    refine ⟨r, hr, ?_⟩
    intro p hp
    simpa using hball hp
  choose r hr_pos hball using hcont_t
  let V : I → Set I := fun t => Metric.ball t (min (r t) δ)
  have hV_nhds : ∀ t ∈ (Set.univ : Set I), V t ∈ 𝓝 t := fun t _ =>
    Metric.ball_mem_nhds t (lt_min (hr_pos t) hδ_pos)
  obtain ⟨T, -, hTcover⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set I)).elim_nhds_subcover V hV_nhds
  let W : Set (C(I, ℝ) × C(I, ℝ)) :=
    {p | ∀ s ∈ T, p ∈ Metric.ball (g, z) (r s)}
  have hW_nhds : W ∈ 𝓝 (g, z) := by
    have hW_eq : W = ⋂ s ∈ T, Metric.ball (g, z) (r s) := by
      ext p
      simp [W]
    rw [hW_eq]
    exact (Filter.biInter_finset_mem T).2 fun s _ => Metric.ball_mem_nhds _ (hr_pos s)
  filter_upwards [hW_nhds] with p hp
  have hp_mem : ∀ s ∈ T, p ∈ Metric.ball (g, z) (r s) := hp
  intro t
  have hcov : t ∈ ⋃ s ∈ T, V s := hTcover (Set.mem_univ t)
  simp only [Set.mem_iUnion] at hcov
  obtain ⟨s, hsT, htV⟩ := hcov
  have ht_dist : dist t s < min (r s) δ := Metric.mem_ball.mp htV
  have hdist_r : dist t s < r s := lt_of_lt_of_le ht_dist (min_le_left _ _)
  have hdist_δ : dist t s < δ := lt_of_lt_of_le ht_dist (min_le_right _ _)
  have hp_dist : dist p (g, z) < r s := Metric.mem_ball.mp (hp_mem s hsT)
  have hp3_dist : dist ((p.1, (p.2, t)) : C(I, ℝ) × C(I, ℝ) × I) (g, z, s) < r s := by
    rw [Prod.dist_eq, max_lt_iff]
    rw [Prod.dist_eq, max_lt_iff] at hp_dist
    refine ⟨hp_dist.1, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hp_dist.2, hdist_r⟩
  have h1 : dist (lineMin p.1 p.2 t) (lineMin g z s) < ε / 2 := by
    simpa using hball s (p.1, (p.2, t)) hp3_dist
  have hdist_δ' : dist s t < δ := by rwa [dist_comm] at hdist_δ
  have h2 : dist (lineMin g z s) (lineMin g z t) < ε / 2 :=
    hδ (a := s) (b := t) hdist_δ'
  have h3 : dist (lineMin p.1 p.2 t) (lineMin g z t) < ε :=
    (dist_triangle _ _ _).trans_lt (by linarith)
  simpa [Real.dist_eq] using h3

/-- The mass of the times whose label is at most `c` and whose least label on the ancestral line
is in `[a, b]` can only jump up in the limit. -/
theorem upperSemicontinuousAt_volume_lineMin {g z : C(I, ℝ)} (h0 : g 0 = 0)
    (hnonneg : ∀ t, 0 ≤ g t) (hz : ∀ s t, codingDist g s t = 0 → z s = z t) (a b c : ℝ) :
    UpperSemicontinuousAt (fun p : C(I, ℝ) × C(I, ℝ) =>
      (volume : Measure I) {t | lineMin p.1 p.2 t ∈ Set.Icc a b ∧ p.2 t ≤ c}) (g, z) := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn => ?_⟩
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgt : (1 : ℝ) / δ < (n : ℝ) + 1 := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)]
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      (by linarith [(div_lt_iff₀ hδ).mp hgt])
  let S : (C(I, ℝ) × C(I, ℝ)) → Set I := fun p =>
    {t | lineMin p.1 p.2 t ∈ Set.Icc a b ∧ p.2 t ≤ c}
  let B : ℕ → Set I := fun n =>
    {t | lineMin g z t ∈ Set.Icc (a - ε n) (b + ε n) ∧ z t ≤ c + ε n}
  have hB_anti : Antitone B := by
    intro m n hmn t ht
    have hε_mono : ε n ≤ ε m :=
      one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
        (by exact_mod_cast Nat.succ_le_succ hmn)
    obtain ⟨⟨h1, h2⟩, h3⟩ := (show lineMin g z t ∈ Set.Icc (a - ε n) (b + ε n) ∧
      z t ≤ c + ε n from by simpa [B] using ht)
    change lineMin g z t ∈ Set.Icc (a - ε m) (b + ε m) ∧ z t ≤ c + ε m
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hL_meas : Measurable fun t : I => lineMin g z t :=
    (continuous_lineMin_fixed h0 hnonneg hz).measurable
  have hB_meas : ∀ n, MeasurableSet (B n) := by
    intro n
    change MeasurableSet {t : I | lineMin g z t ∈ Set.Icc (a - ε n) (b + ε n) ∧
      z t ≤ c + ε n}
    exact (hL_meas isClosed_Icc.measurableSet).inter
      (isClosed_le z.continuous continuous_const).measurableSet
  have hInter : (⋂ n, B n) = S (g, z) := by
    ext t
    constructor
    · intro ht
      have ht_n : ∀ n, t ∈ B n := fun n => Set.mem_iInter.mp ht n
      have h1 : ∀ n, a - ε n ≤ lineMin g z t := fun n =>
        (show lineMin g z t ∈ Set.Icc (a - ε n) (b + ε n) ∧ z t ≤ c + ε n from
          by simpa [B] using ht_n n).1.1
      have h2 : ∀ n, lineMin g z t ≤ b + ε n := fun n =>
        (show lineMin g z t ∈ Set.Icc (a - ε n) (b + ε n) ∧ z t ≤ c + ε n from
          by simpa [B] using ht_n n).1.2
      have h3 : ∀ n, z t ≤ c + ε n := fun n =>
        (show lineMin g z t ∈ Set.Icc (a - ε n) (b + ε n) ∧ z t ≤ c + ε n from
          by simpa [B] using ht_n n).2
      have hL : Tendsto (fun _ : ℕ => lineMin g z t) atTop (𝓝 (lineMin g z t)) :=
        tendsto_const_nhds
      have ha_lim : Tendsto (fun n => a - ε n) atTop (𝓝 a) := by
        simpa using tendsto_const_nhds.sub hε_tend
      have hb_lim : Tendsto (fun n => b + ε n) atTop (𝓝 b) := by
        simpa using tendsto_const_nhds.add hε_tend
      have hc_lim : Tendsto (fun n => c + ε n) atTop (𝓝 c) := by
        simpa using tendsto_const_nhds.add hε_tend
      change lineMin g z t ∈ Set.Icc a b ∧ z t ≤ c
      exact ⟨⟨le_of_tendsto_of_tendsto ha_lim hL (Eventually.of_forall h1),
              le_of_tendsto_of_tendsto hL hb_lim (Eventually.of_forall h2)⟩,
             le_of_tendsto_of_tendsto tendsto_const_nhds hc_lim (Eventually.of_forall h3)⟩
    · intro ht
      obtain ⟨⟨h1, h2⟩, h3⟩ := (show lineMin g z t ∈ Set.Icc a b ∧ z t ≤ c from
        by simpa [S] using ht)
      rw [Set.mem_iInter]
      intro n
      change lineMin g z t ∈ Set.Icc (a - ε n) (b + ε n) ∧ z t ≤ c + ε n
      exact ⟨⟨by linarith [hε_pos n], by linarith [hε_pos n]⟩, by linarith [hε_pos n]⟩
  have hfin : ∃ n, (volume : Measure I) (B n) ≠ ⊤ := by
    refine ⟨0, ne_top_of_le_ne_top ENNReal.one_ne_top ?_⟩
    have hle : (volume : Measure I) (B 0) ≤ (volume : Measure I) Set.univ :=
      measure_mono (Set.subset_univ _)
    have h1 : (volume : Measure I) Set.univ = 1 := measure_univ
    rwa [h1] at hle
  have hB_tend : Tendsto ((volume : Measure I) ∘ B) atTop
      (𝓝 ((volume : Measure I) (⋂ n, B n))) :=
    MeasureTheory.tendsto_measure_iInter_atTop
      (fun n => (hB_meas n).nullMeasurableSet) hB_anti hfin
  have hB_tend' : Tendsto ((volume : Measure I) ∘ B) atTop
      (𝓝 ((volume : Measure I) (S (g, z)))) := by
    simpa [hInter] using hB_tend
  intro y hy
  have hev_n : ∀ᶠ n in atTop, (volume : Measure I) (B n) < y :=
    (tendsto_order.mp hB_tend').2 y hy
  obtain ⟨n, hn_lt⟩ := hev_n.exists
  have hεn : 0 < ε n := hε_pos n
  have hline : ∀ᶠ p : C(I, ℝ) × C(I, ℝ) in 𝓝 (g, z),
      ∀ t, |lineMin p.1 p.2 t - lineMin g z t| < ε n :=
    eventually_forall_abs_lineMin_sub_lt h0 hnonneg hz hεn
  have hz_close : ∀ᶠ p : C(I, ℝ) × C(I, ℝ) in 𝓝 (g, z),
      ∀ t, |p.2 t - z t| < ε n := by
    have hcont : ContinuousAt (fun p : C(I, ℝ) × C(I, ℝ) => p.2) (g, z) :=
      continuous_snd.continuousAt
    have hdist : ∀ᶠ p : C(I, ℝ) × C(I, ℝ) in 𝓝 (g, z), dist p.2 z < ε n :=
      hcont.tendsto.eventually (Metric.ball_mem_nhds z hεn)
    filter_upwards [hdist] with p hp t
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt (by simpa [Metric.mem_ball] using hp)
  filter_upwards [hline, hz_close] with p hpline hpz
  have hsub : S p ⊆ B n := by
    intro t ht
    obtain ⟨hL_in, hz_le⟩ := (show lineMin p.1 p.2 t ∈ Set.Icc a b ∧ p.2 t ≤ c from
      by simpa [S] using ht)
    have h1 := hpline t
    have h2 := hpz t
    rw [abs_lt] at h1 h2
    change lineMin g z t ∈ Set.Icc (a - ε n) (b + ε n) ∧ z t ≤ c + ε n
    exact ⟨⟨by linarith [hL_in.1, h1.1, h1.2],
            by linarith [hL_in.2, h1.1, h1.2]⟩,
           by linarith [hz_le, h2.1, h2.2]⟩
  exact (measure_mono hsub).trans_lt hn_lt

end BrownianMap

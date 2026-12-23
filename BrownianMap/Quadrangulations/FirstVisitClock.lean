/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.TreeLaw
public import BGW.Tree.ContourVertices
public import BGW.Tree.ContourInterpolation

/-!
# First visits of the vertices by the contour are regularly spaced

In a uniform plane tree with `n` edges, the first visits of the vertices by the contour,
in depth-first order, follow the times `i / n` uniformly in probability.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.ContinuumTrees

namespace BrownianMap

/-- The first visit of the vertex of index `i`, in depth-first order, differs from `2 i` by at
most the greatest height. -/
theorem abs_idxOf_vertexContour_sub_le (t : PlaneTree) (i : ℕ) (hi : i < t.size) :
    |(t.vertexContour.idxOf (t.vertices.getD i []) : ℝ) - 2 * i| ≤ ‖t.contourFunction‖ := by
  set u := t.vertices.getD i [] with hu
  have hlen : i < t.vertices.length := by rwa [t.length_vertices]
  have hget : t.vertices[i]? = some u := by
    simp [hu, List.getD, List.getElem?_eq_getElem hlen]
  have hi' : i < t.vertices.length := hlen
  have hidx : t.vertices.idxOf u = i := by
    have h := List.get_idxOf (nodup_vertices t) ⟨i, hi'⟩
    have hgetelem : t.vertices.get ⟨i, hi'⟩ = u := by
      rw [List.get_eq_getElem]
      have := List.getElem?_eq_getElem hlen
      rw [hget] at this
      exact (Option.some.inj this).symm
    rwa [hgetelem] at h
  have hu_mem : u ∈ t.vertices := List.mem_of_getElem? hget
  have hu_vertex : t.IsVertex u := (mem_vertices_iff t u).mp hu_mem
  have hbalance := idxOf_vertexContour_add_length t u hu_vertex
  rw [hidx] at hbalance
  set σ := t.vertexContour.idxOf u with hσ
  have hσ_eq : σ = 2 * i - u.length := by omega
  have hvc : t.vertexContour.length = t.contour.length := by
    rw [← map_length_vertexContour, List.length_map]
  have hσ_lt : σ < t.contour.length := by
    rw [hσ, ← hvc]
    exact List.idxOf_lt_length_of_mem ((mem_vertexContour_iff t u).mpr hu_vertex)
  have hcv : t.contour[σ]'hσ_lt = u.length := by
    have hc := getElem?_contour_first_visit hget
    rw [← hσ_eq, List.getElem?_eq_getElem hσ_lt] at hc
    exact Option.some.inj hc
  have hval : t.contourFunction (t.contourTime ⟨σ, hσ_lt⟩) = (u.length : ℝ) := by
    rw [t.contourFunction_contourTime]
    simp [hcv]
  have hnorm : |((u.length : ℕ) : ℝ)| ≤ ‖t.contourFunction‖ := by
    have h1 := ContinuousMap.norm_coe_le_norm t.contourFunction (t.contourTime ⟨σ, hσ_lt⟩)
    rw [Real.norm_eq_abs, hval] at h1
    exact h1
  have hcast : (σ : ℝ) + ((u.length : ℕ) : ℝ) = 2 * (i : ℝ) := by
    exact_mod_cast hbalance
  have hdiff : (σ : ℝ) - 2 * i = -((u.length : ℕ) : ℝ) := by
    linarith
  rw [hdiff, abs_neg]
  exact hnorm

/-- A probability measure on a measurable space has real measure at most one on every set. -/
private theorem measureReal_le_one {α : Type*} {m : MeasurableSpace α}
    (μ : ProbabilityMeasure α) (s : Set α) : (μ : Measure α).real s ≤ 1 := by
  calc (μ : Measure α).real s ≤ (μ : Measure α).real Set.univ :=
        measureReal_mono (Set.subset_univ s)
    _ = 1 := by
        rw [Measure.real_def]
        have h : (μ : Measure α) Set.univ = 1 := measure_univ
        rw [h]
        simp

/-- An event whose first visit differs from `2 i` implies that the height contour exceeds
`2 n ε` on the tree with `n` edges. -/
private theorem firstVisit_event_subset (ε : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (t : PlaneTreeWithEdges n) :
    (∃ i ≤ n, ε < |(t.1.vertexContour.idxOf (t.1.vertices.getD i []) : ℝ) / (2 * n) -
      (i : ℝ) / n|) →
      ε * Real.sqrt (2 * n) < ‖(Real.sqrt (2 * n))⁻¹ • t.1.contourFunction‖ := by
  rintro ⟨i, hi, hgt⟩
  have hi_lt : i < t.1.size := by
    have hsize : t.1.size = n + 1 := t.2
    omega
  have hbound := abs_idxOf_vertexContour_sub_le t.1 i hi_lt
  set σ := t.1.vertexContour.idxOf (t.1.vertices.getD i []) with hσ
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have habs : |(σ : ℝ) / (2 * n) - (i : ℝ) / n| =
      |(σ : ℝ) - 2 * (i : ℝ)| / (2 * (n : ℝ)) := by
    have heq : (σ : ℝ) / (2 * n) - (i : ℝ) / n =
        ((σ : ℝ) - 2 * (i : ℝ)) / (2 * (n : ℝ)) := by
      field_simp
    rw [heq, abs_div, abs_of_pos h2n]
  have hC : 2 * (n : ℝ) * ε < ‖t.1.contourFunction‖ := by
    have h1 : ε < |(σ : ℝ) - 2 * (i : ℝ)| / (2 * (n : ℝ)) := by
      rwa [← habs]
    have h2 : |(σ : ℝ) - 2 * (i : ℝ)| / (2 * (n : ℝ)) ≤
        ‖t.1.contourFunction‖ / (2 * (n : ℝ)) :=
      div_le_div_of_nonneg_right hbound h2n.le
    have h3 : ε < ‖t.1.contourFunction‖ / (2 * (n : ℝ)) := lt_of_lt_of_le h1 h2
    calc 2 * (n : ℝ) * ε
        < 2 * (n : ℝ) * (‖t.1.contourFunction‖ / (2 * (n : ℝ))) :=
          mul_lt_mul_of_pos_left h3 h2n
      _ = ‖t.1.contourFunction‖ := by field_simp
  have ha : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hnorm : ‖(Real.sqrt (2 * (n : ℝ)))⁻¹ • t.1.contourFunction‖ =
      ‖t.1.contourFunction‖ / Real.sqrt (2 * (n : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    rw [← div_eq_inv_mul]
  rw [hnorm]
  have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have h1 : ε * Real.sqrt (2 * (n : ℝ)) =
      2 * (n : ℝ) * ε / Real.sqrt (2 * (n : ℝ)) := by
    rw [eq_div_iff (ne_of_gt ha)]
    have h3 : ε * Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) =
        ε * (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ))) := by ring
    rw [h3, ← sq, hsq]
    ring
  rw [h1]
  exact div_lt_div_of_pos_right hC ha

/-- The real measure of the tail event that the norm exceeds `K` tends to zero. -/
private theorem tendsto_real_measure_norm_tail (Q : ProbabilityMeasure C(unitInterval, ℝ)) :
    Tendsto (fun K : ℕ => (Q : Measure C(unitInterval, ℝ)).real
      {g : C(unitInterval, ℝ) | (K : ℝ) ≤ ‖g‖}) atTop (𝓝 0) := by
  let F : ℕ → Set C(unitInterval, ℝ) := fun K => {g | (K : ℝ) ≤ ‖g‖}
  have hclosed : ∀ K, IsClosed (F K) := fun K => isClosed_Ici.preimage continuous_norm
  have hanti : Antitone F := by
    intro K L hKL g hg
    simp only [F, Set.mem_ofPred_eq] at hg ⊢
    exact le_trans (Nat.cast_le.mpr hKL) hg
  have hinter : (⋂ K, F K) = ∅ := by
    ext g
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨K, hK⟩ := exists_nat_gt ‖g‖
    exact ⟨K, not_le.mpr hK⟩
  have hmeas : ∀ K, NullMeasurableSet (F K) (Q : Measure C(unitInterval, ℝ)) :=
    fun K => (hclosed K).measurableSet.nullMeasurableSet
  have hlim := tendsto_measure_iInter_atTop
    (μ := (Q : Measure C(unitInterval, ℝ))) (s := F)
    hmeas hanti ⟨0, measure_ne_top _ _⟩
  simp only [Function.comp_def] at hlim
  rw [hinter, measure_empty] at hlim
  have hreal : Tendsto (fun K : ℕ => ((Q : Measure C(unitInterval, ℝ)) (F K)).toReal)
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_toReal_zero_iff]
    exact hlim
  simpa [Measure.real_def, F] using hreal

/-- **First visits are regularly spaced.** In a uniform plane tree with `n` edges, the first
visits of the vertices by the contour, in depth-first order, follow the times `i / n` uniformly,
in probability. -/
theorem tendsto_firstVisit_sub (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (uniformLaw (PlaneTreeWithEdges n) :
        Measure (PlaneTreeWithEdges n)).real
        {t | ∃ i ≤ n, ε < |(t.1.vertexContour.idxOf (t.1.vertices.getD i []) : ℝ) / (2 * n) -
          (i : ℝ) / n|})
      atTop (𝓝 0) := by
  let φ : (n : ℕ) → PlaneTreeWithEdges n → C(unitInterval, ℝ) :=
    fun n t => (Real.sqrt (2 * n))⁻¹ • t.1.contourFunction
  let P : (n : ℕ) → ProbabilityMeasure C(unitInterval, ℝ) :=
    fun n => (uniformLaw (PlaneTreeWithEdges n)).map (φ n)
  let Q : ProbabilityMeasure C(unitInterval, ℝ) := StandardBrownianExcursion.law
  let E : (n : ℕ) → Set (PlaneTreeWithEdges n) := fun n =>
    {t | ∃ i ≤ n, ε < |(t.1.vertexContour.idxOf (t.1.vertices.getD i []) : ℝ) / (2 * n) -
      (i : ℝ) / n|}
  let F : ℕ → Set C(unitInterval, ℝ) := fun K => {g | (K : ℝ) ≤ ‖g‖}
  have hlim : Tendsto P atTop (𝓝 Q) := tendsto_uniform_contour
  have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt (2 * (n : ℝ))) atTop atTop := by
    have h2n : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    exact Real.tendsto_sqrt_atTop.comp h2n
  have hεsqrt : Tendsto (fun n : ℕ => ε * Real.sqrt (2 * (n : ℝ))) atTop atTop :=
    hsqrt_atTop.const_mul_atTop hε
  have hbound (K : ℕ) :
      atTop.limsup (fun n => (uniformLaw (PlaneTreeWithEdges n) :
          Measure (PlaneTreeWithEdges n)).real (E n)) ≤
        (Q : Measure C(unitInterval, ℝ)).real (F K) := by
    have hclosed : IsClosed (F K) := isClosed_Ici.preimage continuous_norm
    have hFmeas : MeasurableSet (F K) := hclosed.measurableSet
    have hev : ∀ᶠ n : ℕ in atTop,
        (uniformLaw (PlaneTreeWithEdges n) : Measure (PlaneTreeWithEdges n)).real (E n) ≤
          (P n : Measure C(unitInterval, ℝ)).real (F K) := by
      have hK : ∀ᶠ n : ℕ in atTop, (K : ℝ) ≤ ε * Real.sqrt (2 * n) :=
        hεsqrt.eventually (eventually_ge_atTop (K : ℝ))
      filter_upwards [hK, eventually_ge_atTop 1] with n hKn hn
      have hsub : E n ⊆ φ n ⁻¹' F K := by
        intro t ht
        have hlt := firstVisit_event_subset ε hn t ht
        exact le_of_lt (lt_of_le_of_lt hKn hlt)
      have h1 : (uniformLaw (PlaneTreeWithEdges n) : Measure (PlaneTreeWithEdges n)).real (E n) ≤
          (uniformLaw (PlaneTreeWithEdges n) :
            Measure (PlaneTreeWithEdges n)).real (φ n ⁻¹' F K) :=
        measureReal_mono hsub
      have hmap : (P n : Measure C(unitInterval, ℝ)) (F K) =
          (uniformLaw (PlaneTreeWithEdges n) :
            Measure (PlaneTreeWithEdges n)) (φ n ⁻¹' F K) := by
        change ((uniformLaw (PlaneTreeWithEdges n) :
          Measure (PlaneTreeWithEdges n)).map (φ n)) (F K) = _
        exact Measure.map_apply Measurable.of_discrete hFmeas
      rw [Measure.real_def, Measure.real_def, hmap]
      exact h1
    have hupper : atTop.IsBoundedUnder (· ≤ ·)
        (fun n => (P n : Measure C(unitInterval, ℝ)).real (F K)) :=
      isBoundedUnder_of ⟨1, fun n => measureReal_le_one (P n) (F K)⟩
    have hcob : atTop.IsCoboundedUnder (· ≤ ·)
        (fun n => (uniformLaw (PlaneTreeWithEdges n) :
          Measure (PlaneTreeWithEdges n)).real (E n)) :=
      isCoboundedUnder_le_of_le atTop (fun n => measureReal_nonneg)
    have hstep : atTop.limsup (fun n => (uniformLaw (PlaneTreeWithEdges n) :
          Measure (PlaneTreeWithEdges n)).real (E n)) ≤
        atTop.limsup (fun n => (P n : Measure C(unitInterval, ℝ)).real (F K)) :=
      Filter.limsup_le_limsup hev hcob hupper
    refine hstep.trans ?_
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hclosed
    have hleft_fin : ∀ n, (P n : Measure C(unitInterval, ℝ)) (F K) ≠ ⊤ :=
      fun n => measure_ne_top _ _
    have hQfin : (Q : Measure C(unitInterval, ℝ)) (F K) ≠ ⊤ := measure_ne_top _ _
    have hupper' : atTop.IsBoundedUnder (· ≤ ·)
        (fun n => ((P n : Measure C(unitInterval, ℝ)) (F K)).toReal) :=
      isBoundedUnder_of ⟨1, fun n => by
        simpa [Measure.real_def] using measureReal_le_one (P n) (F K)⟩
    change atTop.limsup (fun n => ((P n : Measure C(unitInterval, ℝ)) (F K)).toReal) ≤
      ((Q : Measure C(unitInterval, ℝ)) (F K)).toReal
    rw [← ENNReal.toReal_limsup (Eventually.of_forall hleft_fin) hupper']
    exact ENNReal.toReal_mono hQfin hport
  have htail : Tendsto (fun K : ℕ => (Q : Measure C(unitInterval, ℝ)).real (F K))
      atTop (𝓝 0) := tendsto_real_measure_norm_tail Q
  have hlimsup_le : atTop.limsup (fun n => (uniformLaw (PlaneTreeWithEdges n) :
      Measure (PlaneTreeWithEdges n)).real (E n)) ≤ 0 :=
    ge_of_tendsto htail (Eventually.of_forall hbound)
  have hu_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun n =>
      (uniformLaw (PlaneTreeWithEdges n) : Measure (PlaneTreeWithEdges n)).real (E n)) :=
    isBoundedUnder_of ⟨1, fun n => measureReal_le_one (uniformLaw (PlaneTreeWithEdges n)) (E n)⟩
  refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
  have hev := eventually_lt_add_pos_of_limsup_le hu_bdd hlimsup_le hδ
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change ((uniformLaw (PlaneTreeWithEdges n) :
    Measure (PlaneTreeWithEdges n)).real (E n)) < δ
  simpa using hlt

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.CornerLaw
public import BrownianMap.Limits.GraftLimit
public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Probability.MixtureLimit
public import BrownianMap.Probability.Uniform
public import BrownianMap.Quadrangulations.GraftContour
public import BrownianMap.Quadrangulations.GraftCount
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import all BrownianMap.Limits.CornerLaw
import all BrownianMap.Limits.TripleLaw

/-!
# The joint limit of a tree and the tree with a grafted part removed

We couple uniform trees with two uniform corners to the tree obtained by removing the grafted part
between the corners. The joint laws are tight, the first marginal is the product of the limit of
the rescaled triples with Lebesgue measure on the square, almost every point satisfies the
relations of a removal, and on a narrow event the law of the reduced tree is controlled uniformly by
the limits of uniform trees with a uniform time.
-/

@[expose] public section

open Filter MeasureTheory Topology Set
open scoped ENNReal unitInterval NNReal BoundedContinuousFunction

namespace BrownianMap

/-- The space of rescaled contours, labels and distances. -/
private abbrev RemovalTriple := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)

/-- The joint space of a tree, two corner times, three removal times, the reduced tree and the
grafting time. -/
private abbrev RemovalState :=
  ((RemovalTriple × I × I) × (I × I × I) × (RemovalTriple × I))

private instance secondCountableTopologyEitherRemovalState :
    SecondCountableTopologyEither (RemovalTriple × I × I)
      ((I × I × I) × (RemovalTriple × I)) :=
  secondCountableTopologyEither_of_left _ _

private instance borelSpaceRemovalState : BorelSpace RemovalState :=
  Prod.borelSpace

private instance opensMeasurableSpaceRemovalState : OpensMeasurableSpace RemovalState :=
  BorelSpace.opensMeasurable

private instance polishSpaceRemovalTriple : PolishSpace RemovalTriple :=
  @instPolishSpaceOfSeparableSpaceOfIsCompletelyMetrizableSpace RemovalTriple _
    inferInstance inferInstance

private instance polishSpaceRemovalPair : PolishSpace (RemovalTriple × I) :=
  @instPolishSpaceOfSeparableSpaceOfIsCompletelyMetrizableSpace (RemovalTriple × I) _
    inferInstance inferInstance

private instance separableSpaceRemovalState : TopologicalSpace.SeparableSpace RemovalState :=
  inferInstance

private instance completelyPseudoMetrizableRemovalState :
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace RemovalState :=
  inferInstance

/-- A tree with `n` edges and two marked corners. -/
private abbrev MarkedTree (n : ℕ) : Type :=
  IncrementTreeWithEdges n × Fin (2 * n + 1) × Fin (2 * n + 1)

/-- The uniform law on trees with `n` edges and two marked corners. -/
private noncomputable def markedLaw (n : ℕ) : ProbabilityMeasure (MarkedTree n) :=
  uniformLaw (MarkedTree n)

private lemma exists_graftData (n : ℕ) (x : MarkedTree n) :
    ∃ d : IncrementTree × IncrementTree × ℕ × ℕ,
      IncrementTree.IsGraftAt x.1.1 d.1 d.2.1 d.2.2.1 d.2.2.2 x.2.1 x.2.2 := by
  obtain ⟨T₀, J, p, b, h⟩ := IncrementTree.exists_isGraftAt (k := (x.2.1 : ℕ))
    (v := (x.2.2 : ℕ)) x.1.1
    (by have h := x.2.1.isLt; have hT := x.1.2; omega)
    (by have h := x.2.2.isLt; have hT := x.1.2; omega)
  exact ⟨(T₀, J, p, b), h⟩

/-- The decomposition of a marked tree at its two corners, with a chosen grafted part. -/
private noncomputable def graftData (n : ℕ) (x : MarkedTree n) :
    IncrementTree × IncrementTree × ℕ × ℕ :=
  Classical.choose (exists_graftData n x)

/-- The chosen decomposition satisfies the relations of a grafting. -/
private lemma graftData_spec (n : ℕ) (x : MarkedTree n) :
    IncrementTree.IsGraftAt x.1.1 (graftData n x).1 (graftData n x).2.1
      (graftData n x).2.2.1 (graftData n x).2.2.2 x.2.1 x.2.2 :=
  Classical.choose_spec (exists_graftData n x)

/-- The rescaled triple of the reduced tree in the chosen decomposition. -/
private noncomputable def graftBaseTriple (n : ℕ) (x : MarkedTree n) : RemovalTriple :=
  let T₀ := (graftData n x).1
  IncrementTreeWithEdges.scaledTriple (n := T₀.numNodes) ⟨T₀, rfl⟩

/-- The map from a tree with two marked corners to the joint state of a removal. -/
private noncomputable def removalMap (n : ℕ) (x : MarkedTree n) : RemovalState :=
  let d := graftData n x
  let T₀ := d.1
  let J := d.2.1
  let p := d.2.2.1
  let b := d.2.2.2
  ((x.1.scaledTriple, cornerTime n (x.2.1 : ℕ), cornerTime n (x.2.2 : ℕ)),
    (cornerTime n p, cornerTime n (p + 2 * J.numNodes), cornerTime n b),
    (graftBaseTriple n x, cornerTime T₀.numNodes p))

/-- The joint law of a uniform tree with two marked corners and its removal data. -/
private noncomputable def removalLaw (n : ℕ) : ProbabilityMeasure RemovalState :=
  (markedLaw n).map (removalMap n)

private lemma removalMap_measurable (n : ℕ) : Measurable (removalMap n) :=
  measurable_of_countable _

/-- The grid time of a corner, written as a real number. -/
private lemma cornerTime_coe_eq {m k : ℕ} (hk : k ≤ 2 * m) :
    (cornerTime m k : ℝ) = (k : ℝ) / ((2 * m : ℕ) : ℝ) := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    have hk0 : k = 0 := by omega
    subst hk0
    simp [cornerTime]
  · have hmpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * m)
    have h0 : 0 ≤ (k : ℝ) / ((2 * m : ℕ) : ℝ) := by positivity
    have h1 : (k : ℝ) / ((2 * m : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hmpos]
      exact_mod_cast hk
    rw [cornerTime, Set.projIcc_of_mem _ ⟨h0, h1⟩]

private lemma sum_range_inv_sqrt_le (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), (1 : ℝ) / Real.sqrt ((m : ℝ) + 1) ≤
      2 * Real.sqrt ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ]
      have hcast : ((M + 1 : ℕ) : ℝ) + 1 = (M : ℝ) + 2 := by push_cast; ring
      have hterm : (1 : ℝ) / Real.sqrt (((M + 1 : ℕ) : ℝ) + 1) =
          1 / Real.sqrt ((M : ℝ) + 2) := by rw [hcast]
      rw [hterm]
      have hstep : (1 : ℝ) / Real.sqrt ((M : ℝ) + 2) ≤
          2 * (Real.sqrt ((M : ℝ) + 2) - Real.sqrt ((M : ℝ) + 1)) := by
        set a : ℝ := Real.sqrt ((M : ℝ) + 2)
        set b : ℝ := Real.sqrt ((M : ℝ) + 1)
        have ha_pos : 0 < a := Real.sqrt_pos.2 (by positivity)
        have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
        have hb_le_a : b ≤ a := Real.sqrt_le_sqrt (by norm_num)
        have hdiff : a - b = 1 / (a + b) := by
          have hsum_ne : a + b ≠ 0 := by positivity
          field_simp [hsum_ne]
          have ha2 : a ^ 2 = (M : ℝ) + 2 := Real.sq_sqrt (by positivity)
          have hb2 : b ^ 2 = (M : ℝ) + 1 := Real.sq_sqrt (by positivity)
          nlinarith
        rw [hdiff]
        have hden_le : a + b ≤ 2 * a := by linarith
        have hden_pos : 0 < a + b := by positivity
        have hinv : 1 / (2 * a) ≤ 1 / (a + b) := by
          rw [one_div, one_div]
          exact inv_anti₀ (by positivity) hden_le
        calc (1 : ℝ) / a = 2 * (1 / (2 * a)) := by field_simp
          _ ≤ 2 * (1 / (a + b)) := by gcongr
      calc ∑ m ∈ Finset.range (M + 1), (1 : ℝ) / Real.sqrt ((m : ℝ) + 1) +
            1 / Real.sqrt ((M : ℝ) + 2)
          ≤ 2 * Real.sqrt ((M : ℝ) + 1) + 1 / Real.sqrt ((M : ℝ) + 2) := by
            gcongr
        _ ≤ 2 * Real.sqrt ((M : ℝ) + 1) +
              2 * (Real.sqrt ((M : ℝ) + 2) - Real.sqrt ((M : ℝ) + 1)) := by
            linarith
        _ = 2 * Real.sqrt ((M : ℝ) + 2) := by ring
        _ = 2 * Real.sqrt (((M + 1 : ℕ) : ℝ) + 1) := by rw [hcast]

private lemma sum_inv_sqrt_weight_le_six (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      (1 : ℝ) / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1)) ≤ 6 := by
  let f : ℕ → ℝ := fun m =>
    1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))
  let c : ℝ := Real.sqrt (2 / ((n : ℝ) + 1))
  let b : ℕ → ℝ := fun m => c * (1 / Real.sqrt ((m : ℝ) + 1))
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hf_symm (m : ℕ) (hm : m ≤ n) : f m = f (n - m) := by
    dsimp [f]
    have hmR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hm
    rw [hsub]
    congr 1
    ring_nf
  have hlow (m : ℕ) (hm : 2 * m ≤ n) : f m ≤ b m := by
    dsimp [f, b]
    have hm' : (m : ℝ) ≤ (n : ℝ) / 2 := by
      have hmn : (2 * (m : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hm
      linarith
    have hfact : (1 / 2 : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) - m + 1 := by linarith
    have hA : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hBpos : 0 < ((n : ℝ) - m + 1) := by
      have hn0 : 0 ≤ (n : ℝ) - m := by linarith
      linarith
    have hB : Real.sqrt ((1 / 2 : ℝ) * ((n : ℝ) + 1)) ≤
        Real.sqrt ((n : ℝ) - m + 1) := Real.sqrt_le_sqrt hfact
    have hBpos' : 0 < Real.sqrt ((1 / 2 : ℝ) * ((n : ℝ) + 1)) :=
      Real.sqrt_pos.2 (by positivity)
    have hden : Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1)) =
        Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((n : ℝ) - m + 1) :=
      Real.sqrt_mul (by positivity) _
    rw [hden]
    have hdiv : 1 / (Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((n : ℝ) - m + 1)) =
        (1 / Real.sqrt ((m : ℝ) + 1)) *
          (1 / Real.sqrt ((n : ℝ) - m + 1)) := by field_simp
    rw [hdiv]
    have hinv : 1 / Real.sqrt ((n : ℝ) - m + 1) ≤
        1 / Real.sqrt ((1 / 2 : ℝ) * ((n : ℝ) + 1)) := by
      rw [one_div, one_div]
      exact inv_anti₀ hBpos' hB
    have hc_eq : c = 1 / Real.sqrt ((1 / 2 : ℝ) * ((n : ℝ) + 1)) := by
      dsimp [c]
      rw [one_div, ← Real.sqrt_inv]
      congr 1
      field_simp
    rw [hc_eq]
    calc (1 / Real.sqrt ((m : ℝ) + 1)) *
          (1 / Real.sqrt ((n : ℝ) - m + 1))
        ≤ (1 / Real.sqrt ((m : ℝ) + 1)) *
          (1 / Real.sqrt ((1 / 2 : ℝ) * ((n : ℝ) + 1))) := by
          gcongr
      _ = (1 / Real.sqrt ((1 / 2 : ℝ) * ((n : ℝ) + 1))) *
          (1 / Real.sqrt ((m : ℝ) + 1)) := by ring
  have hCtotal :
      ∑ m ∈ Finset.range (n + 1), b m ≤ 2 * Real.sqrt 2 := by
    have hsum_b : ∑ m ∈ Finset.range (n + 1), b m =
        c * ∑ m ∈ Finset.range (n + 1), (1 / Real.sqrt ((m : ℝ) + 1)) := by
      dsimp [b]
      rw [Finset.mul_sum]
    rw [hsum_b]
    have hsum0 := sum_range_inv_sqrt_le n
    have hc_nonneg' : 0 ≤ c := hc_nonneg
    calc c * ∑ m ∈ Finset.range (n + 1), (1 / Real.sqrt ((m : ℝ) + 1))
        ≤ c * (2 * Real.sqrt ((n : ℝ) + 1)) := by gcongr
      _ = 2 * (c * Real.sqrt ((n : ℝ) + 1)) := by ring
      _ = 2 * Real.sqrt 2 := by
          congr 1
          dsimp [c]
          have hnpos : 0 < (n : ℝ) + 1 := by positivity
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) + 1)]
          have hsqrtne : Real.sqrt ((n : ℝ) + 1) ≠ 0 :=
            Real.sqrt_ne_zero'.2 hnpos
          field_simp [hsqrtne]
  have hsplit : ∑ m ∈ Finset.range (n + 1), f m =
      (∑ m ∈ Finset.range (n + 1), if 2 * m ≤ n then f m else 0) +
      (∑ m ∈ Finset.range (n + 1), if 2 * m ≤ n then 0 else f m) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : 2 * m ≤ n
    · rw [ite_eq_left h, ite_eq_left h, add_zero]
    · rw [ite_eq_right h, ite_eq_right h, zero_add]
  have hpart1 :
      ∑ m ∈ Finset.range (n + 1), (if 2 * m ≤ n then f m else 0) ≤
        ∑ m ∈ Finset.range (n + 1), b m := by
    apply Finset.sum_le_sum
    intro m hm
    by_cases h : 2 * m ≤ n
    · rw [ite_eq_left h]
      exact hlow m h
    · rw [ite_eq_right h]
      dsimp [b]
      exact mul_nonneg hc_nonneg (by positivity)
  have hpart2 :
      ∑ m ∈ Finset.range (n + 1), (if 2 * m ≤ n then 0 else f m) ≤
        ∑ m ∈ Finset.range (n + 1), b m := by
    have hle_reflect : ∀ m ∈ Finset.range (n + 1),
        (if 2 * m ≤ n then 0 else f m) ≤ b (n - m) := by
      intro m hm
      have hmn : m ≤ n := by
        have := Finset.mem_range.mp hm
        omega
      by_cases h : 2 * m ≤ n
      · rw [ite_eq_left h]
        dsimp [b]
        exact mul_nonneg hc_nonneg (by positivity)
      · have h2 : 2 * (n - m) ≤ n := by omega
        rw [ite_eq_right h]
        rw [hf_symm m hmn]
        have hlow' := hlow (n - m) h2
        exact hlow'
    calc ∑ m ∈ Finset.range (n + 1), (if 2 * m ≤ n then 0 else f m)
        ≤ ∑ m ∈ Finset.range (n + 1), b (n - m) :=
          Finset.sum_le_sum hle_reflect
      _ = ∑ m ∈ Finset.range (n + 1), b m := by
          have h := Finset.sum_range_reflect b (n + 1)
          simpa [Nat.add_sub_cancel] using h
      _ ≤ ∑ m ∈ Finset.range (n + 1), b m := le_rfl
  have htotal : ∑ m ∈ Finset.range (n + 1), f m ≤ 4 * Real.sqrt 2 := by
    calc ∑ m ∈ Finset.range (n + 1), f m
        ≤ (∑ m ∈ Finset.range (n + 1), b m) +
          (∑ m ∈ Finset.range (n + 1), b m) := by
            rw [hsplit]
            exact add_le_add hpart1 hpart2
      _ = 2 * ∑ m ∈ Finset.range (n + 1), b m := by ring
      _ ≤ 2 * (2 * Real.sqrt 2) := by gcongr
      _ = 4 * Real.sqrt 2 := by ring
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hfinal : 4 * Real.sqrt 2 ≤ 6 := by linarith
  exact htotal.trans hfinal

private lemma lintegral_uniformLaw_fst {α β : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (h : α → ℝ≥0∞) :
    ∫⁻ y, h y.1 ∂(uniformLaw (α × β) : Measure (α × β)) =
      ∫⁻ x, h x ∂(uniformLaw α : Measure α) := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [lintegral_uniformLaw, lintegral_uniformLaw]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  rw [Fintype.card_prod, Nat.cast_mul]
  have hβ0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := β))
  have hβt : (Fintype.card β : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [mul_comm (Fintype.card β : ℝ≥0∞)]
  exact ENNReal.mul_div_mul_right _ _ hβ0 hβt

private lemma uniformLaw_map_fst {α β : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β] :
    (uniformLaw (α × β) : Measure (α × β)).map Prod.fst =
      (uniformLaw α : Measure α) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  have hcomp : (fun y : α × β => s.indicator (fun _ => (1 : ℝ≥0∞)) y.1) =
      (Prod.fst ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) := by
    ext y
    by_cases hy : y.1 ∈ s <;> simp [Set.indicator, hy]
  calc (uniformLaw (α × β) : Measure (α × β)) (Prod.fst ⁻¹' s)
      = ∫⁻ y, (Prod.fst ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) y
          ∂(uniformLaw (α × β) : Measure (α × β)) := by
          exact (lintegral_indicator_one
            (μ := (uniformLaw (α × β) : Measure (α × β)))
            (hs.preimage measurable_fst)).symm
    _ = ∫⁻ y, s.indicator (fun _ => (1 : ℝ≥0∞)) y.1
          ∂(uniformLaw (α × β) : Measure (α × β)) := by rw [← hcomp]
    _ = ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x
          ∂(uniformLaw α : Measure α) := lintegral_uniformLaw_fst _
    _ = (uniformLaw α : Measure α) s := lintegral_indicator_one hs

private lemma uniformLaw_map_fst_comp {α β χ : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace χ]
    (h : α → χ) (hh : Measurable h) :
    (uniformLaw (α × β) : Measure (α × β)).map (fun y => h y.1) =
      (uniformLaw α : Measure α).map h := by
  have hcomp : (fun y : α × β => h y.1) = h ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map hh measurable_fst, uniformLaw_map_fst]

private lemma markedLaw_map_scaledTriple (n : ℕ) :
    ((markedLaw n : Measure (MarkedTree n)).map (fun x => x.1.scaledTriple)) =
      (scaledTripleLaw n : Measure RemovalTriple) := by
  have hmeas : Measurable
      (fun T : IncrementTreeWithEdges n => IncrementTreeWithEdges.scaledTriple T) :=
    Measurable.of_discrete
  have h := uniformLaw_map_fst_comp (α := IncrementTreeWithEdges n)
    (β := Fin (2 * n + 1) × Fin (2 * n + 1)) (χ := RemovalTriple)
    (fun T : IncrementTreeWithEdges n => T.scaledTriple) hmeas
  simpa [markedLaw, MarkedTree, scaledTripleLaw] using h

private lemma exists_lintegral_iSup_isGraftAt_le_nonneg :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n r : ℕ, 1 ≤ n → 1 ≤ r → ∀ f : IncrementTree → ℕ → ℝ≥0∞,
      ∫⁻ x, (⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
          (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
            |(x.2.1 : ℤ) - b| ≤ r), f T₀ p)
          ∂(uniformLaw
            (IncrementTreeWithEdges n × Fin (2 * n + 1) × Fin (2 * n + 1)) :
            Measure (IncrementTreeWithEdges n × Fin (2 * n + 1) × Fin (2 * n + 1))) ≤
        ENNReal.ofReal (C * √((r : ℝ) / n)) *
          ∑ m ∈ Finset.range (n + 1),
            ENNReal.ofReal (1 / √(((m : ℝ) + 1) * ((n : ℝ) - m + 1))) *
              ∫⁻ y, f y.1.1 y.2
                ∂(uniformLaw (IncrementTreeWithEdges m × Fin (2 * m + 1)) :
                  Measure (IncrementTreeWithEdges m × Fin (2 * m + 1))) := by
  obtain ⟨C, hC⟩ := exists_lintegral_iSup_isGraftAt_le
  by_cases hC0 : 0 ≤ C
  · exact ⟨C, hC0, hC⟩
  · refine ⟨0, le_rfl, fun n r hn hr f => ?_⟩
    have h := hC n r hn hr f
    have hneg : C * Real.sqrt ((r : ℝ) / (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0) (Real.sqrt_nonneg _)
    have hzero : ENNReal.ofReal (C * Real.sqrt ((r : ℝ) / (n : ℝ))) = 0 :=
      ENNReal.ofReal_eq_zero.mpr hneg
    rw [hzero, zero_mul] at h
    have hzero' : ENNReal.ofReal ((0 : ℝ) * Real.sqrt ((r : ℝ) / (n : ℝ))) = 0 := by simp
    rw [hzero', zero_mul]
    exact h

private lemma scaledTriple_subtype_irrel {n m : ℕ} (T : IncrementTree)
    (hn : T.numNodes = n) (hm : T.numNodes = m) :
    IncrementTreeWithEdges.scaledTriple (⟨T, hn⟩ : IncrementTreeWithEdges n) =
      IncrementTreeWithEdges.scaledTriple (⟨T, hm⟩ : IncrementTreeWithEdges m) := by
  cases hn
  cases hm
  rfl

/-- The law of the rescaled triple of the reduced tree. -/
private noncomputable def baseTripleLaw (n : ℕ) : ProbabilityMeasure RemovalTriple :=
  (markedLaw n).map (graftBaseTriple n)

private lemma lintegral_scaledTriple_indicator_compl {m : ℕ} {K : Set RemovalTriple}
    (hK : MeasurableSet Kᶜ) :
    ∫⁻ T : IncrementTreeWithEdges m,
        (Kᶜ).indicator (fun _ => (1 : ℝ≥0∞)) T.scaledTriple
        ∂(uniformLaw (IncrementTreeWithEdges m) : Measure (IncrementTreeWithEdges m)) =
      (scaledTripleLaw m : Measure RemovalTriple) Kᶜ := by
  have hmeas : Measurable
      (fun T : IncrementTreeWithEdges m => IncrementTreeWithEdges.scaledTriple T) :=
    Measurable.of_discrete
  calc ∫⁻ T : IncrementTreeWithEdges m,
        (Kᶜ).indicator (fun _ => (1 : ℝ≥0∞)) T.scaledTriple
        ∂(uniformLaw (IncrementTreeWithEdges m) : Measure (IncrementTreeWithEdges m))
      = ∫⁻ e : RemovalTriple, (Kᶜ).indicator (fun _ => (1 : ℝ≥0∞)) e
          ∂((uniformLaw (IncrementTreeWithEdges m) : Measure (IncrementTreeWithEdges m)).map
            (fun T : IncrementTreeWithEdges m => T.scaledTriple)) := by
          exact (lintegral_map (measurable_const.indicator hK) hmeas).symm
    _ = ∫⁻ e : RemovalTriple, (Kᶜ).indicator (fun _ => (1 : ℝ≥0∞)) e
          ∂(scaledTripleLaw m : Measure RemovalTriple) := rfl
    _ = (scaledTripleLaw m : Measure RemovalTriple) Kᶜ :=
          lintegral_indicator_one hK

private lemma isTightMeasureSet_range_succ_baseTripleLaw
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n r : ℕ, 1 ≤ n → 1 ≤ r → ∀ f : IncrementTree → ℕ → ℝ≥0∞,
      ∫⁻ x, (⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
          (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
            |(x.2.1 : ℤ) - b| ≤ r), f T₀ p)
          ∂(uniformLaw
            (IncrementTreeWithEdges n × Fin (2 * n + 1) × Fin (2 * n + 1)) :
            Measure (IncrementTreeWithEdges n × Fin (2 * n + 1) × Fin (2 * n + 1))) ≤
        ENNReal.ofReal (C * √((r : ℝ) / n)) *
          ∑ m ∈ Finset.range (n + 1),
            ENNReal.ofReal (1 / √(((m : ℝ) + 1) * ((n : ℝ) - m + 1))) *
              ∫⁻ y, f y.1.1 y.2
                ∂(uniformLaw (IncrementTreeWithEdges m × Fin (2 * m + 1)) :
                  Measure (IncrementTreeWithEdges m × Fin (2 * m + 1)))) :
    IsTightMeasureSet (Set.range fun m : ℕ =>
      (baseTripleLaw (m + 1) : Measure RemovalTriple)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let M : ℝ≥0∞ := ENNReal.ofReal (6 * C * Real.sqrt 3) + 1
  have hMtop : M ≠ ∞ := by
    dsimp [M]
    simp
  let δ : ℝ≥0∞ := ε / M
  have hδpos : 0 < δ := ENNReal.div_pos hε.ne' hMtop
  obtain ⟨K, hK, hKle⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      isTightMeasureSet_range_scaledTripleLaw) δ hδpos
  refine ⟨K, hK, fun μ hμ => ?_⟩
  obtain ⟨m, rfl⟩ := hμ
  let n : ℕ := m + 1
  have hn : 1 ≤ n := by omega
  let r : ℕ := 2 * n + 1
  have hr : 1 ≤ r := by omega
  let f : IncrementTree → ℕ → ℝ≥0∞ := fun T₀ _ =>
    (Kᶜ).indicator (fun _ => (1 : ℝ≥0∞))
      (IncrementTreeWithEdges.scaledTriple (n := T₀.numNodes) ⟨T₀, rfl⟩)
  have hKmeas : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  have hbound_n := hbound n r hn hr f
  have hbase_eq : (baseTripleLaw n : Measure RemovalTriple) Kᶜ =
      ∫⁻ x : MarkedTree n, (Kᶜ).indicator (fun _ => (1 : ℝ≥0∞))
        (graftBaseTriple n x) ∂(markedLaw n : Measure (MarkedTree n)) := by
    have hmeas : Measurable (graftBaseTriple n) := measurable_of_countable _
    have hmap : ((markedLaw n : Measure (MarkedTree n)).map (graftBaseTriple n)) =
        (baseTripleLaw n : Measure RemovalTriple) := rfl
    rw [← hmap, ← lintegral_indicator_one hKmeas]
    exact lintegral_map (measurable_const.indicator hKmeas) hmeas
  have hle_integrand : ∀ x : MarkedTree n,
      (Kᶜ).indicator (fun _ => (1 : ℝ≥0∞)) (graftBaseTriple n x) ≤
        (⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
          (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
            |(x.2.1 : ℤ) - b| ≤ r), f T₀ p) := by
    intro x
    let d := graftData n x
    let T₀ := d.1
    let J := d.2.1
    let p := d.2.2.1
    let b := d.2.2.2
    have hspec : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 :=
      graftData_spec n x
    have hk_le : (x.2.1 : ℕ) ≤ 2 * n := by
      have h := x.2.1.isLt
      omega
    have hv_le : (x.2.2 : ℕ) ≤ 2 * n := by
      have h := x.2.2.isLt
      omega
    have hb_le : b ≤ 2 * n := by
      have hb := hspec.mem_uIcc
      rw [Set.mem_uIcc] at hb
      omega
    have hdiff : |(x.2.1 : ℤ) - (b : ℤ)| ≤ r := by
      rw [abs_le]
      omega
    have hgraft : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
        |(x.2.1 : ℤ) - b| ≤ r := ⟨hspec, hdiff⟩
    have hbase : graftBaseTriple n x =
        IncrementTreeWithEdges.scaledTriple (n := T₀.numNodes) ⟨T₀, rfl⟩ := rfl
    rw [hbase]
    change f T₀ p ≤ _
    let P : IncrementTree → IncrementTree → ℕ → ℕ → Prop := fun T₀ J p b =>
      IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
        |(x.2.1 : ℤ) - b| ≤ r
    have hP : f T₀ p ≤ ⨆ (_ : P T₀ J p b), f T₀ p :=
      le_iSup (fun _ : P T₀ J p b => f T₀ p) hgraft
    have hb : f T₀ p ≤ ⨆ (b' : ℕ) (_ : P T₀ J p b'), f T₀ p :=
      hP.trans (le_iSup (fun b' : ℕ => ⨆ (_ : P T₀ J p b'), f T₀ p) b)
    have hp : f T₀ p ≤ ⨆ (p' : ℕ) (b' : ℕ) (_ : P T₀ J p' b'), f T₀ p' :=
      hb.trans (le_iSup (fun p' : ℕ =>
        ⨆ (b' : ℕ) (_ : P T₀ J p' b'), f T₀ p') p)
    have hJ : f T₀ p ≤ ⨆ (J' : IncrementTree) (p' : ℕ) (b' : ℕ)
        (_ : P T₀ J' p' b'), f T₀ p' :=
      hp.trans (le_iSup (fun J' : IncrementTree =>
        ⨆ (p' : ℕ) (b' : ℕ) (_ : P T₀ J' p' b'), f T₀ p') J)
    have hT : f T₀ p ≤ ⨆ (T₀' : IncrementTree) (J' : IncrementTree) (p' : ℕ) (b' : ℕ)
        (_ : P T₀' J' p' b'), f T₀' p' :=
      hJ.trans (le_iSup (fun T₀' : IncrementTree =>
        ⨆ (J' : IncrementTree) (p' : ℕ) (b' : ℕ)
          (_ : P T₀' J' p' b'), f T₀' p') T₀)
    simpa [P] using hT
  have hint_le :
      (baseTripleLaw n : Measure RemovalTriple) Kᶜ ≤
        ∫⁻ x : MarkedTree n, (⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
          (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
            |(x.2.1 : ℤ) - b| ≤ r), f T₀ p)
          ∂(markedLaw n : Measure (MarkedTree n)) := by
    rw [hbase_eq]
    exact lintegral_mono hle_integrand
  have hmarked_eq :
      (markedLaw n : Measure (MarkedTree n)) =
        (uniformLaw (IncrementTreeWithEdges n × Fin (2 * n + 1) ×
          Fin (2 * n + 1)) : Measure (IncrementTreeWithEdges n × Fin (2 * n + 1) ×
          Fin (2 * n + 1))) := rfl
  rw [hmarked_eq] at hint_le
  have hcorner_eq : ∀ l : ℕ,
      ∫⁻ y : IncrementTreeWithEdges l × Fin (2 * l + 1), f y.1.1 y.2
        ∂(uniformLaw (IncrementTreeWithEdges l × Fin (2 * l + 1)) :
          Measure (IncrementTreeWithEdges l × Fin (2 * l + 1))) =
      (scaledTripleLaw l : Measure RemovalTriple) Kᶜ := by
    intro l
    let hfun : IncrementTreeWithEdges l → ℝ≥0∞ := fun T =>
      (Kᶜ).indicator (fun _ => (1 : ℝ≥0∞))
        (IncrementTreeWithEdges.scaledTriple (n := l) T)
    have hf_eq : (fun y : IncrementTreeWithEdges l × Fin (2 * l + 1) =>
        f y.1.1 y.2) = fun y => hfun y.1 := by
      funext y
      simp [f, hfun, scaledTriple_subtype_irrel y.1.1 rfl y.1.2]
    rw [hf_eq]
    rw [lintegral_uniformLaw_fst (h := hfun)]
    exact lintegral_scaledTriple_indicator_compl (K := K) hKmeas
  have hsum_le :
      ∑ l ∈ Finset.range (n + 1),
          ENNReal.ofReal (1 / Real.sqrt (((l : ℝ) + 1) * ((n : ℝ) - l + 1))) *
            ∫⁻ y, f y.1.1 y.2
              ∂(uniformLaw (IncrementTreeWithEdges l × Fin (2 * l + 1)) :
                Measure (IncrementTreeWithEdges l × Fin (2 * l + 1)))
        ≤ ENNReal.ofReal 6 * δ := by
    calc ∑ l ∈ Finset.range (n + 1),
          ENNReal.ofReal (1 / Real.sqrt (((l : ℝ) + 1) * ((n : ℝ) - l + 1))) *
            ∫⁻ y, f y.1.1 y.2
              ∂(uniformLaw (IncrementTreeWithEdges l × Fin (2 * l + 1)) :
                Measure (IncrementTreeWithEdges l × Fin (2 * l + 1)))
        ≤ ∑ l ∈ Finset.range (n + 1),
          ENNReal.ofReal (1 / Real.sqrt (((l : ℝ) + 1) * ((n : ℝ) - l + 1))) * δ := by
          apply Finset.sum_le_sum
          intro l _
          rw [hcorner_eq l]
          gcongr
          exact hKle (scaledTripleLaw l : Measure RemovalTriple) ⟨l, rfl⟩
      _ = (∑ l ∈ Finset.range (n + 1),
            ENNReal.ofReal (1 / Real.sqrt (((l : ℝ) + 1) * ((n : ℝ) - l + 1)))) * δ := by
          rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal 6 * δ := by
          gcongr
          have hnonneg : ∀ l ∈ Finset.range (n + 1),
              0 ≤ (1 : ℝ) / Real.sqrt (((l : ℝ) + 1) * ((n : ℝ) - l + 1)) := by
            intro l _; positivity
          rw [← ENNReal.ofReal_sum_of_nonneg hnonneg]
          exact ENNReal.ofReal_le_ofReal (sum_inv_sqrt_weight_le_six n)
  have hratio_le : Real.sqrt ((r : ℝ) / (n : ℝ)) ≤ Real.sqrt 3 := by
    apply Real.sqrt_le_sqrt
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hnpos]
    have hrle : (r : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      dsimp [r]
      push_cast
      nlinarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hrle, hn1]
  have hsqrt_bound :
      ENNReal.ofReal (C * Real.sqrt ((r : ℝ) / (n : ℝ))) ≤
        ENNReal.ofReal (C * Real.sqrt 3) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left hratio_le hC
  calc (baseTripleLaw n : Measure RemovalTriple) Kᶜ
      ≤ ∫⁻ x : MarkedTree n, (⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
          (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
            |(x.2.1 : ℤ) - b| ≤ r), f T₀ p)
          ∂(markedLaw n : Measure (MarkedTree n)) := hint_le
    _ ≤ ENNReal.ofReal (C * Real.sqrt ((r : ℝ) / (n : ℝ))) *
          ∑ l ∈ Finset.range (n + 1),
            ENNReal.ofReal (1 / Real.sqrt (((l : ℝ) + 1) * ((n : ℝ) - l + 1))) *
              ∫⁻ y, f y.1.1 y.2
                ∂(uniformLaw (IncrementTreeWithEdges l × Fin (2 * l + 1)) :
                  Measure (IncrementTreeWithEdges l × Fin (2 * l + 1))) := hbound_n
    _ ≤ ENNReal.ofReal (C * Real.sqrt 3) * (ENNReal.ofReal 6 * δ) := by
          gcongr
    _ = ENNReal.ofReal (6 * C * Real.sqrt 3) * δ := by
          rw [← mul_assoc]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
    _ ≤ M * δ := by
          gcongr
          dsimp [M]
          exact le_add_right le_rfl
    _ = ε := by
          dsimp [δ, M]
          exact ENNReal.mul_div_cancel (by simp) hMtop

private lemma removalLaw_map_fst (n : ℕ) :
    (removalLaw n).map Prod.fst =
      (markedLaw n).map (fun x : MarkedTree n =>
        (x.1.scaledTriple, cornerTime n (x.2.1 : ℕ), cornerTime n (x.2.2 : ℕ))) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((markedLaw n : Measure (MarkedTree n)).map (removalMap n)).map Prod.fst =
    (markedLaw n : Measure (MarkedTree n)).map
      (fun x : MarkedTree n =>
        (x.1.scaledTriple, cornerTime n (x.2.1 : ℕ), cornerTime n (x.2.2 : ℕ)))
  rw [Measure.map_map measurable_fst (removalMap_measurable n)]
  rfl

private lemma isTightMeasureSet_range_succ_removalLaw
    (hTt : IsTightMeasureSet (Set.range fun n : ℕ =>
      (scaledTripleLaw n : Measure RemovalTriple)))
    (hBt : IsTightMeasureSet (Set.range fun m : ℕ =>
      (baseTripleLaw (m + 1) : Measure RemovalTriple))) :
    IsTightMeasureSet (Set.range fun m : ℕ =>
      (removalLaw (m + 1) : Measure RemovalState)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨KA, hKA, hKAle⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hTt) (ε / 2) hε2
  obtain ⟨KD, hKD, hKDle⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hBt) (ε / 2) hε2
  let K : Set RemovalState :=
    (KA ×ˢ (univ ×ˢ univ)) ×ˢ
      ((univ ×ˢ (univ ×ˢ univ)) ×ˢ (KD ×ˢ univ))
  have hK : IsCompact K := by
    dsimp [K]
    exact (hKA.prod (isCompact_univ.prod isCompact_univ)).prod
      ((isCompact_univ.prod (isCompact_univ.prod isCompact_univ)).prod
        (hKD.prod isCompact_univ))
  refine ⟨K, hK, fun μ hμ => ?_⟩
  obtain ⟨m, rfl⟩ := hμ
  let n : ℕ := m + 1
  have hmeasY : Measurable (removalMap n) := removalMap_measurable n
  have hKmeas : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  have hmap_apply : (removalLaw n : Measure RemovalState) Kᶜ =
      (markedLaw n : Measure (MarkedTree n)) ((removalMap n) ⁻¹' Kᶜ) := by
    change ((markedLaw n : Measure (MarkedTree n)).map (removalMap n)) Kᶜ = _
    rw [Measure.map_apply hmeasY hKmeas]
  have hsub : (removalMap n) ⁻¹' Kᶜ ⊆
      (fun x : MarkedTree n => x.1.scaledTriple) ⁻¹' KAᶜ ∪
      (fun x : MarkedTree n => graftBaseTriple n x) ⁻¹' KDᶜ := by
    intro x hx
    by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : x.1.scaledTriple ∈ KA := by simpa using h1
    have h2' : graftBaseTriple n x ∈ KD := by simpa using h2
    apply hx
    simp [K, removalMap, h1', h2']
  have hunion := measure_union_le (μ := (markedLaw n : Measure (MarkedTree n)))
    ((fun x : MarkedTree n => x.1.scaledTriple) ⁻¹' KAᶜ)
    ((fun x : MarkedTree n => graftBaseTriple n x) ⁻¹' KDᶜ)
  have hAeq :
      (markedLaw n : Measure (MarkedTree n))
        ((fun x : MarkedTree n => x.1.scaledTriple) ⁻¹' KAᶜ) =
      (scaledTripleLaw n : Measure RemovalTriple) KAᶜ := by
    have hm : Measurable (fun x : MarkedTree n => x.1.scaledTriple) := measurable_of_countable _
    rw [← Measure.map_apply hm hKA.isClosed.measurableSet.compl,
      markedLaw_map_scaledTriple n]
  have hBeq :
      (markedLaw n : Measure (MarkedTree n))
        ((fun x : MarkedTree n => graftBaseTriple n x) ⁻¹' KDᶜ) =
      (baseTripleLaw n : Measure RemovalTriple) KDᶜ := by
    have hm : Measurable (graftBaseTriple n) := measurable_of_countable _
    rw [← Measure.map_apply hm hKD.isClosed.measurableSet.compl]
    rfl
  calc (removalLaw n : Measure RemovalState) Kᶜ
      = (markedLaw n : Measure (MarkedTree n)) ((removalMap n) ⁻¹' Kᶜ) := hmap_apply
    _ ≤ (markedLaw n : Measure (MarkedTree n))
          ((fun x : MarkedTree n => x.1.scaledTriple) ⁻¹' KAᶜ ∪
            (fun x : MarkedTree n => graftBaseTriple n x) ⁻¹' KDᶜ) := measure_mono hsub
    _ ≤ (markedLaw n : Measure (MarkedTree n))
          ((fun x : MarkedTree n => x.1.scaledTriple) ⁻¹' KAᶜ) +
        (markedLaw n : Measure (MarkedTree n))
          ((fun x : MarkedTree n => graftBaseTriple n x) ⁻¹' KDᶜ) := hunion
    _ = (scaledTripleLaw n : Measure RemovalTriple) KAᶜ +
        (baseTripleLaw n : Measure RemovalTriple) KDᶜ := by rw [hAeq, hBeq]
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        · exact hKAle (scaledTripleLaw n : Measure RemovalTriple) ⟨n, rfl⟩
        · exact hKDle (baseTripleLaw n : Measure RemovalTriple) ⟨m, rfl⟩
    _ = ε := ENNReal.add_halves ε

private lemma isTightMeasureSet_range_removalLaw
    (hTt : IsTightMeasureSet (Set.range fun n : ℕ =>
      (scaledTripleLaw n : Measure RemovalTriple)))
    (hBt : IsTightMeasureSet (Set.range fun m : ℕ =>
      (baseTripleLaw (m + 1) : Measure RemovalTriple))) :
    IsTightMeasureSet (Set.range fun n : ℕ => (removalLaw n : Measure RemovalState)) := by
  have hsucc := isTightMeasureSet_range_succ_removalLaw hTt hBt
  have hsingle : IsTightMeasureSet {(removalLaw 0 : Measure RemovalState)} :=
    isTightMeasureSet_singleton
  have hunion := hsingle.union hsucc
  refine hunion.subset ?_
  rintro μ ⟨n, rfl⟩
  cases n with
  | zero => exact Or.inl rfl
  | succ m => exact Or.inr ⟨m, rfl⟩

private lemma ae_isRemoval_of_tendsto_removalLaw
    {nseq : ℕ → ℕ} (hnmono : StrictMono nseq)
    {Q : ProbabilityMeasure RemovalState}
    (hQlim : Tendsto (fun j => removalLaw (nseq j)) atTop (𝓝 Q)) :
    ∀ᵐ x ∂(Q : Measure RemovalState),
      IsRemoval x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2
        x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1.2.1 x.2.2.1.2.2 x.2.2.2 := by
  have hsupp : ∀ᵐ x ∂(Q : Measure RemovalState), x ∈ (Q : Measure RemovalState).support :=
    Measure.support_mem_ae
  refine hsupp.mono fun x hx => ?_
  let ball : ℕ → Set RemovalState := fun k => Metric.ball x (1 / ((k : ℝ) + 1))
  have hball_pos (k : ℕ) : 0 < (Q : Measure RemovalState) (ball k) :=
    (Measure.mem_support_iff_forall (μ := (Q : Measure RemovalState)) x).1 hx _
      (Metric.ball_mem_nhds x (by positivity))
  let P : ℕ → ℕ → Prop := fun k j =>
    ∃ u : MarkedTree (nseq j), removalMap (nseq j) u ∈ ball k
  have hP (k : ℕ) : ∃ᶠ j in atTop, P k j := by
    have hopen : IsOpen (ball k) := Metric.isOpen_ball
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQlim hopen
    have hlimpos : 0 < atTop.liminf fun j =>
        (removalLaw (nseq j) : Measure RemovalState) (ball k) :=
      lt_of_lt_of_le (hball_pos k) hport
    let f : ℕ → ℝ≥0∞ := fun j =>
      (removalLaw (nseq j) : Measure RemovalState) (ball k)
    have hcob : atTop.IsCoboundedUnder (· ≥ ·) f := ⟨⊤, fun _ _ => le_top⟩
    have hbdd : atTop.IsBoundedUnder (· ≥ ·) f :=
      ⟨0, Eventually.of_forall fun _ => zero_le⟩
    have hev_pos : ∀ᶠ j in atTop, 0 < f j :=
      (Filter.le_liminf_iff (x := atTop.liminf f) hcob hbdd).1 le_rfl 0 hlimpos
    refine hev_pos.frequently.mono fun j hj => ?_
    change 0 < (removalLaw (nseq j) : Measure RemovalState) (ball k) at hj
    have hmeas : Measurable (removalMap (nseq j)) := removalMap_measurable _
    have hball_meas : MeasurableSet (ball k) := hopen.measurableSet
    have hj_match : 0 < ((markedLaw (nseq j) : Measure (MarkedTree (nseq j))).map
        (removalMap (nseq j))) (ball k) := by
      simpa [removalLaw] using hj
    rw [Measure.map_apply hmeas hball_meas] at hj_match
    obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hj_match.ne'
    exact ⟨u, hu⟩
  obtain ⟨kseq, hkseq_mono, hPk⟩ := extraction_forall_of_frequently hP
  let u : ∀ i, MarkedTree (nseq (kseq i)) := fun i => Classical.choose (hPk i)
  have hu_ball (i : ℕ) : removalMap (nseq (kseq i)) (u i) ∈ ball i :=
    Classical.choose_spec (hPk i)
  let n : ℕ → ℕ := fun i => nseq (kseq i)
  have hnmono' : StrictMono n := hnmono.comp hkseq_mono
  have hntop : Tendsto n atTop atTop := hnmono'.tendsto_atTop
  have hdist : Tendsto (fun i => dist (removalMap (n i) (u i)) x) atTop (𝓝 0) :=
    squeeze_zero (fun i => dist_nonneg)
      (fun i => (Metric.mem_ball.mp (hu_ball i)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hstate : Tendsto (fun i => removalMap (n i) (u i)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr hdist
  let T : ∀ i, IncrementTreeWithEdges (n i) := fun i => (u i).1
  let kk : ℕ → ℕ := fun i => ((u i).2.1 : ℕ)
  let vv : ℕ → ℕ := fun i => ((u i).2.2 : ℕ)
  let T₀ : ℕ → IncrementTree := fun i => (graftData (n i) (u i)).1
  let J : ℕ → IncrementTree := fun i => (graftData (n i) (u i)).2.1
  let p : ℕ → ℕ := fun i => (graftData (n i) (u i)).2.2.1
  let b : ℕ → ℕ := fun i => (graftData (n i) (u i)).2.2.2
  let p2 : ℕ → ℕ := fun i => p i + 2 * (J i).numNodes
  have hg : ∀ i, IncrementTree.IsGraftAt (T i).1 (T₀ i) (J i) (p i) (b i) (kk i) (vv i) :=
    fun i => graftData_spec (n i) (u i)
  have hT : Tendsto (fun i => (T i).scaledTriple) atTop (𝓝 x.1.1) := by
    have hf : Continuous (fun s : RemovalState => s.1.1) := by fun_prop
    have h := (hf.tendsto x).comp hstate
    simpa [Function.comp_def, removalMap, T] using h
  have hT0 : Tendsto (fun i => IncrementTreeWithEdges.scaledTriple
      (n := (T₀ i).numNodes) ⟨T₀ i, rfl⟩) atTop (𝓝 x.2.2.1) := by
    have hf : Continuous (fun s : RemovalState => s.2.2.1) := by fun_prop
    have h := (hf.tendsto x).comp hstate
    simpa [Function.comp_def, removalMap, graftBaseTriple, T₀] using h
  have hkI : Tendsto (fun i => cornerTime (n i) (kk i)) atTop (𝓝 x.1.2.1) := by
    have hf : Continuous (fun s : RemovalState => s.1.2.1) := by fun_prop
    have h := (hf.tendsto x).comp hstate
    simpa [Function.comp_def, removalMap, kk] using h
  have hvI : Tendsto (fun i => cornerTime (n i) (vv i)) atTop (𝓝 x.1.2.2) := by
    have hf : Continuous (fun s : RemovalState => s.1.2.2) := by fun_prop
    have h := (hf.tendsto x).comp hstate
    simpa [Function.comp_def, removalMap, vv] using h
  have hβ1I : Tendsto (fun i => cornerTime (n i) (p i)) atTop (𝓝 x.2.1.1) := by
    have hf : Continuous (fun s : RemovalState => s.2.1.1) := by fun_prop
    have h := (hf.tendsto x).comp hstate
    simpa [Function.comp_def, removalMap, p] using h
  have hβ2I : Tendsto (fun i => cornerTime (n i) (p2 i)) atTop (𝓝 x.2.1.2.1) := by
    have hf : Continuous (fun s : RemovalState => s.2.1.2.1) := by fun_prop
    have h := (hf.tendsto x).comp hstate
    simpa [Function.comp_def, removalMap, p2, p, J] using h
  have hbI : Tendsto (fun i => cornerTime (n i) (b i)) atTop (𝓝 x.2.1.2.2) := by
    have hf : Continuous (fun s : RemovalState => s.2.1.2.2) := by fun_prop
    have h := (hf.tendsto x).comp hstate
    simpa [Function.comp_def, removalMap, b] using h
  have huI : Tendsto (fun i => cornerTime (T₀ i).numNodes (p i)) atTop (𝓝 x.2.2.2) := by
    have hf : Continuous (fun s : RemovalState => s.2.2.2) := by fun_prop
    have h := (hf.tendsto x).comp hstate
    simpa [Function.comp_def, removalMap, p, T₀] using h
  have hkk_le (i : ℕ) : kk i ≤ 2 * n i := by
    have h := (u i).2.1.isLt
    dsimp [kk, n]
    omega
  have hvv_le (i : ℕ) : vv i ≤ 2 * n i := by
    have h := (u i).2.2.isLt
    dsimp [vv, n]
    omega
  have hsumN (i : ℕ) : n i = (T₀ i).numNodes + (J i).numNodes := by
    have hnum : (T i).1.numNodes = (T₀ i).numNodes + (J i).numNodes := by
      have h := congrArg (fun S : IncrementTree => S.numNodes) (hg i).eq_graft
      rw [IncrementTree.numNodes_graft] at h
      simpa [T] using h
    exact (T i).2.symm.trans hnum
  have hp_le_T0 (i : ℕ) : p i ≤ 2 * (T₀ i).numNodes := (hg i).le
  have hβ1_le (i : ℕ) : p i ≤ 2 * n i := by
    have hsum := hsumN i
    have hle := hp_le_T0 i
    omega
  have hβ2_le (i : ℕ) : p2 i ≤ 2 * n i := by
    have hsum := hsumN i
    have hle := hp_le_T0 i
    dsimp [p2]
    omega
  have hb_le (i : ℕ) : b i ≤ 2 * n i := by
    have hmem := (hg i).mem_uIcc
    rw [Set.mem_uIcc] at hmem
    have hkk := hkk_le i
    have hvv := hvv_le i
    omega
  have tendsto_ratio_of_corner {m k : ℕ → ℕ} {s : I}
      (hI : Tendsto (fun i => cornerTime (m i) (k i)) atTop (𝓝 s))
      (hk : ∀ i, k i ≤ 2 * m i) :
      Tendsto (fun i => (k i : ℝ) / ((2 * m i : ℕ) : ℝ)) atTop (𝓝 (s : ℝ)) := by
    have hreal : Tendsto (fun i => (cornerTime (m i) (k i) : ℝ)) atTop (𝓝 (s : ℝ)) :=
      (continuous_subtype_val.tendsto s).comp hI
    refine hreal.congr' (Eventually.of_forall fun i => ?_)
    exact cornerTime_coe_eq (hk i)
  have hk_ratio := tendsto_ratio_of_corner (m := n) (k := kk) hkI hkk_le
  have hv_ratio := tendsto_ratio_of_corner (m := n) (k := vv) hvI hvv_le
  have hβ1_ratio := tendsto_ratio_of_corner (m := n) (k := p) hβ1I hβ1_le
  have hβ2_ratio := tendsto_ratio_of_corner (m := n) (k := p2) hβ2I hβ2_le
  have hb_ratio := tendsto_ratio_of_corner (m := n) (k := b) hbI hb_le
  have hu_ratio := tendsto_ratio_of_corner (m := fun i => (T₀ i).numNodes) (k := p) huI hp_le_T0
  exact isRemoval_of_tendsto hntop hg hT hT0 hk_ratio hv_ratio hb_ratio
    hβ1_ratio hβ2_ratio hu_ratio

private lemma setLIntegral_le_liminf_of_tendsto
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμs : Tendsto μs atTop (𝓝 μ)) {U : Set X} (hU : IsOpen U) {f : X → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫⁻ x in U, ENNReal.ofReal (f x) ∂(μ : Measure X) ≤
      atTop.liminf (fun j => ∫⁻ x in U, ENNReal.ofReal (f x) ∂(μs j : Measure X)) := by
  classical
  have h_opens : ∀ G : Set X, IsOpen G → (μ : Measure X) G ≤
      atTop.liminf (fun j => (μs j : Measure X) G) :=
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμs hG
  let d : X → ℝ := fun x => if (Uᶜ).Nonempty then Metric.infDist x Uᶜ else 1
  have hd_cont : Continuous d := by
    by_cases h : (Uᶜ).Nonempty
    · simp only [d, ite_eq_left h]
      exact Metric.continuous_infDist_pt Uᶜ
    · simp only [d, ite_eq_right h]
      exact continuous_const
  have hd_nonneg : ∀ x, 0 ≤ d x := by
    intro x
    by_cases h : (Uᶜ).Nonempty
    · simp only [d, ite_eq_left h]
      exact Metric.infDist_nonneg
    · simp only [d, ite_eq_right h]
      norm_num
  have hd_zero_iff : ∀ x, d x = 0 ↔ x ∉ U := by
    intro x
    by_cases h : (Uᶜ).Nonempty
    · simp only [d, ite_eq_left h]
      rw [← (hU.isClosed_compl.mem_iff_infDist_zero h)]
      simp
    · have hUuniv : U = univ := by
        apply Set.eq_univ_iff_forall.mpr
        intro y
        by_contra hy
        exact h ⟨y, hy⟩
      simp only [d, hUuniv, Set.compl_univ]
      simp
  let φ : ℕ → X → ℝ := fun i x => min 1 (((i + 1 : ℕ) : ℝ) * d x)
  let G : ℕ → X → ℝ≥0∞ := fun i x => ENNReal.ofReal (φ i x * f x)
  have hφ_cont (i : ℕ) : Continuous (φ i) := by
    dsimp [φ]
    exact continuous_const.min (continuous_const.mul hd_cont)
  have hφ_nn (i : ℕ) (x : X) : 0 ≤ φ i x := by
    dsimp [φ]
    exact le_min zero_le_one (mul_nonneg (by positivity) (hd_nonneg x))
  have hG_meas (i : ℕ) : Measurable (G i) := by
    have hcont : Continuous (G i) := by
      dsimp [G]
      exact ENNReal.continuous_ofReal.comp ((hφ_cont i).mul hf_cont)
    exact hcont.measurable
  have hG_mono : Monotone G := by
    intro i j hij x
    dsimp [G, φ]
    have hle : (((i + 1 : ℕ) : ℝ) * d x) ≤ (((j + 1 : ℕ) : ℝ) * d x) := by
      have hij' : ((i + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hij 1
      exact mul_le_mul_of_nonneg_right hij' (hd_nonneg x)
    have hmin : min 1 (((i + 1 : ℕ) : ℝ) * d x) ≤
        min 1 (((j + 1 : ℕ) : ℝ) * d x) := min_le_min (le_refl 1) hle
    have hprod : min 1 (((i + 1 : ℕ) : ℝ) * d x) * f x ≤
        min 1 (((j + 1 : ℕ) : ℝ) * d x) * f x := by
      gcongr
      exact hf_nn x
    exact ENNReal.ofReal_le_ofReal hprod
  have hG_sup : ∀ x, (⨆ i, G i x) = U.indicator (fun x => ENNReal.ofReal (f x)) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      apply le_antisymm
      · apply iSup_le
        intro i
        dsimp [G, φ]
        have hle_one : min 1 (((i + 1 : ℕ) : ℝ) * d x) ≤ 1 := min_le_left _ _
        have hprod : min 1 (((i + 1 : ℕ) : ℝ) * d x) * f x ≤ f x := by
          nlinarith [hle_one, hf_nn x]
        exact ENNReal.ofReal_le_ofReal hprod
      · have hdpos : 0 < d x := by
          by_contra hnot
          have hd0 : d x = 0 := le_antisymm (le_of_not_gt hnot) (hd_nonneg x)
          exact ((hd_zero_iff x).1 hd0) hx
        let N : ℕ := ⌈(1 / d x)⌉₊
        have hN : 1 / d x ≤ (N : ℝ) := Nat.le_ceil _
        have hNd : 1 ≤ (N : ℝ) * d x := by
          rw [div_le_iff₀ hdpos] at hN
          exact hN
        have hNle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hprod_ge : 1 ≤ ((N + 1 : ℕ) : ℝ) * d x := by
          nlinarith [hd_nonneg x]
        have hGeq : G N x = ENNReal.ofReal (f x) := by
          dsimp [G, φ]
          rw [min_eq_left hprod_ge, one_mul]
        rw [← hGeq]
        exact le_iSup (fun i => G i x) N
    · rw [Set.indicator_of_notMem hx]
      have hdx : d x = 0 := (hd_zero_iff x).2 hx
      have hzero : ∀ i, G i x = 0 := by
        intro i
        dsimp [G, φ]
        rw [hdx, mul_zero, min_eq_right (by norm_num), zero_mul, ENNReal.ofReal_zero]
      calc (⨆ i, G i x) = ⨆ _ : ℕ, (0 : ℝ≥0∞) := iSup_congr hzero
        _ = 0 := by simp
  have hμ_eq :
      ∫⁻ x, U.indicator (fun x => ENNReal.ofReal (f x)) x ∂(μ : Measure X) =
        ⨆ i, ∫⁻ x, G i x ∂(μ : Measure X) := by
    rw [← lintegral_iSup hG_meas hG_mono]
    apply lintegral_congr
    intro x
    exact (hG_sup x).symm
  have hport_i (i : ℕ) :
      ∫⁻ x, G i x ∂(μ : Measure X) ≤
        atTop.liminf (fun j => ∫⁻ x, G i x ∂(μs j : Measure X)) := by
    have hcont : Continuous (fun x => φ i x * f x) := (hφ_cont i).mul hf_cont
    have hnn : 0 ≤ (fun x => φ i x * f x) :=
      fun x => mul_nonneg (hφ_nn i x) (hf_nn x)
    exact lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      hcont hnn h_opens
  have hle_ind (i : ℕ) :
      atTop.liminf (fun j => ∫⁻ x, G i x ∂(μs j : Measure X)) ≤
        atTop.liminf (fun j => ∫⁻ x in U, ENNReal.ofReal (f x) ∂(μs j : Measure X)) := by
    apply Filter.liminf_le_liminf
    · filter_upwards with j
      rw [← lintegral_indicator hU.measurableSet (fun x => ENNReal.ofReal (f x))]
      apply lintegral_mono
      intro x
      have hle_sup : G i x ≤ ⨆ k, G k x := le_iSup (fun k => G k x) i
      rwa [hG_sup x] at hle_sup
    · exact ⟨0, Eventually.of_forall fun _ => zero_le⟩
    · exact ⟨⊤, fun _ _ => le_top⟩
  have hU_ind :
      ∫⁻ x in U, ENNReal.ofReal (f x) ∂(μ : Measure X) =
        ∫⁻ x, U.indicator (fun x => ENNReal.ofReal (f x)) x ∂(μ : Measure X) :=
    (lintegral_indicator hU.measurableSet _).symm
  rw [hU_ind, hμ_eq]
  exact iSup_le fun i => (hport_i i).trans (hle_ind i)

private lemma sum_ofReal_weight_le_six (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∑ m ∈ Finset.range (n + 1),
      ENNReal.ofReal (a / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) ≤
      ENNReal.ofReal (6 * a) := by
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ENNReal.ofReal (a / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) =
        ENNReal.ofReal a *
          ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) := by
    intro m _
    rw [← ENNReal.ofReal_mul ha]
    congr 1
    rw [div_eq_mul_inv, one_div]
  calc ∑ m ∈ Finset.range (n + 1),
        ENNReal.ofReal (a / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1)))
      = ∑ m ∈ Finset.range (n + 1),
          ENNReal.ofReal a *
            ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) := by
        exact Finset.sum_congr rfl hterm
    _ = ENNReal.ofReal a * ∑ m ∈ Finset.range (n + 1),
          ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal 6 := by
        gcongr
        have hnonneg : ∀ m ∈ Finset.range (n + 1),
            0 ≤ (1 : ℝ) / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1)) := by
          intro m _; positivity
        rw [← ENNReal.ofReal_sum_of_nonneg hnonneg]
        exact ENNReal.ofReal_le_ofReal (sum_inv_sqrt_weight_le_six n)
    _ = ENNReal.ofReal (6 * a) := by
        rw [← ENNReal.ofReal_mul ha]
        congr 1
        ring

private lemma tendsto_ofReal_weight_zero
    {nseq : ℕ → ℕ} (hn : Tendsto nseq atTop atTop)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (r : ℕ → ℕ)
    (hr_bound : ∀ᶠ j in atTop, (r j : ℝ) / (nseq j : ℝ) ≤ 4 * ρ)
    (m : ℕ) :
    Tendsto (fun j => ENNReal.ofReal
      (C * Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) /
        Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1)))) atTop (𝓝 0) := by
  let A : ℝ := C * (2 * Real.sqrt ρ) * Real.sqrt 2 / Real.sqrt ((m : ℝ) + 1)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hn_big : ∀ᶠ j in atTop, 2 * (m + 1) ≤ nseq j :=
    hn.eventually_ge_atTop (2 * (m + 1))
  have hn_pos : ∀ᶠ j in atTop, 0 < (nseq j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_gt_atTop 0)
  have hbound_real : ∀ᶠ j in atTop,
      C * Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) /
          Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1)) ≤
        A * (Real.sqrt (nseq j : ℝ))⁻¹ := by
    filter_upwards [hr_bound, hn_big, hn_pos] with j hrb hbig hnpos
    have hnR : (nseq j : ℝ) ≥ 2 * ((m : ℝ) + 1) := by
      have := hbig
      exact_mod_cast (by omega : 2 * (m + 1) ≤ nseq j)
    have hm_le : (m : ℝ) ≤ (nseq j : ℝ) / 2 := by linarith
    have hsub : (nseq j : ℝ) - m + 1 ≥ (nseq j : ℝ) / 2 := by
      linarith
    have hmpos : 0 < (m : ℝ) + 1 := by positivity
    have hsqrt_m : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 hmpos
    have hsqrt_n : 0 < Real.sqrt (nseq j : ℝ) := Real.sqrt_pos.2 hnpos
    have hterm_nonneg : 0 ≤ Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) := Real.sqrt_nonneg _
    have hratio_le : Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) ≤ 2 * Real.sqrt ρ := by
      have : (r j : ℝ) / (nseq j : ℝ) ≤ 4 * ρ := hrb
      calc Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) ≤ Real.sqrt (4 * ρ) :=
            Real.sqrt_le_sqrt this
        _ = 2 * Real.sqrt ρ := by
            rw [show (4 : ℝ) * ρ = (2 : ℝ) ^ 2 * ρ by ring,
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hnum_le : C * Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) ≤ C * (2 * Real.sqrt ρ) :=
      mul_le_mul_of_nonneg_left hratio_le hC
    have hprod_ge : ((m : ℝ) + 1) * ((nseq j : ℝ) / 2) ≤
        ((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1) :=
      mul_le_mul_of_nonneg_left hsub (le_of_lt hmpos)
    have hsqrt_ge : Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) / 2)) ≤
        Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1)) :=
      Real.sqrt_le_sqrt hprod_ge
    have hsqrt_prod : Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) / 2)) =
        Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (nseq j : ℝ) / Real.sqrt 2) := by
      rw [Real.sqrt_mul (le_of_lt hmpos),
        Real.sqrt_div' (nseq j : ℝ) (by norm_num : (0 : ℝ) ≤ 2)]
    have hden_pos : 0 < Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1)) := by
      have : 0 < ((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1) := by
        have := hsqrt_prod
        have : Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) / 2)) > 0 := by
          rw [hsqrt_prod]
          positivity
        exact Real.sqrt_pos.1 (lt_of_lt_of_le this hsqrt_ge)
      exact Real.sqrt_pos.2 this
    have hden_ge : Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (nseq j : ℝ) / Real.sqrt 2) ≤
        Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1)) := by
      rw [← hsqrt_prod]
      exact hsqrt_ge
    have hinv_le : (Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1)))⁻¹ ≤
        (Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (nseq j : ℝ) / Real.sqrt 2))⁻¹ :=
      inv_anti₀ (by positivity) hden_ge
    have hrhs_eq : (Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (nseq j : ℝ) / Real.sqrt 2))⁻¹ =
        Real.sqrt 2 / Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (nseq j : ℝ))⁻¹ := by
      field_simp [Real.sqrt_ne_zero'.2 hmpos, Real.sqrt_ne_zero'.2 hnpos,
        Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    calc C * Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) /
          Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1))
        = C * Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) *
            (Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1)))⁻¹ := by
          rw [div_eq_mul_inv]
      _ ≤ (C * (2 * Real.sqrt ρ)) *
            (Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1)))⁻¹ := by
          gcongr
      _ ≤ (C * (2 * Real.sqrt ρ)) *
            (Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (nseq j : ℝ) / Real.sqrt 2))⁻¹ := by
          gcongr
      _ = A * (Real.sqrt (nseq j : ℝ))⁻¹ := by
          rw [hrhs_eq]
          dsimp [A]
          field_simp [Real.sqrt_ne_zero'.2 hmpos]
  have hupper : Tendsto (fun j => ENNReal.ofReal (A * (Real.sqrt (nseq j : ℝ))⁻¹))
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun j => A * (Real.sqrt (nseq j : ℝ))⁻¹) atTop (𝓝 0) := by
      have hnR : Tendsto (fun j => (nseq j : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hn
      have hsqrt : Tendsto (fun j => Real.sqrt (nseq j : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp hnR
      have hinv : Tendsto (fun j => (Real.sqrt (nseq j : ℝ))⁻¹) atTop (𝓝 0) :=
        hsqrt.inv_tendsto_atTop
      simpa [mul_zero] using tendsto_const_nhds.mul hinv
    have := ENNReal.tendsto_ofReal hreal
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun _ => zero_le
  · filter_upwards [hbound_real] with j hj
    exact ENNReal.ofReal_le_ofReal hj

private lemma abs_sub_int_le_of_cornerTime_lt {n k b r : ℕ} {ρ : ℝ}
    (hn : 1 ≤ n) (hk : k ≤ 2 * n) (hb : b ≤ 2 * n)
    (hrge : 2 * (n : ℝ) * ρ ≤ (r : ℝ))
    (hlt : |(cornerTime n k : ℝ) - (cornerTime n b : ℝ)| < ρ) :
    |(k : ℤ) - (b : ℤ)| ≤ r := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have hdiff : (cornerTime n k : ℝ) - (cornerTime n b : ℝ) =
      ((k : ℝ) - (b : ℝ)) / (2 * (n : ℝ)) := by
    rw [cornerTime_coe_eq hk, cornerTime_coe_eq hb]
    have h2n : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [h2n]
    field_simp [hnpos.ne']
  have habs : |((k : ℝ) - (b : ℝ))| < 2 * (n : ℝ) * ρ := by
    have h := hlt
    rw [hdiff, abs_div, abs_of_pos hnpos] at h
    have h' := (div_lt_iff₀ hnpos).1 h
    linarith
  have hlim : |((k : ℝ) - (b : ℝ))| ≤ (r : ℝ) := by
    have hlt2 : |((k : ℝ) - (b : ℝ))| < (r : ℝ) := lt_of_lt_of_le habs hrge
    exact hlt2.le
  have hle_int : (|(k : ℤ) - (b : ℤ)| : ℤ) ≤ (r : ℤ) := by
    have hreal : (|(k : ℤ) - (b : ℤ)| : ℝ) ≤ (r : ℝ) := by
      simpa [Int.cast_abs, Int.cast_sub] using hlim
    exact_mod_cast hreal
  exact hle_int

private lemma removalLaw_setIntegral_weighted_le {C₁ : ℝ}
    (hC₁ : ∀ n r : ℕ, 1 ≤ n → 1 ≤ r → ∀ f : IncrementTree → ℕ → ℝ≥0∞,
      ∫⁻ x, (⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
          (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
            |(x.2.1 : ℤ) - b| ≤ r), f T₀ p)
          ∂(uniformLaw
            (IncrementTreeWithEdges n × Fin (2 * n + 1) × Fin (2 * n + 1)) :
            Measure (IncrementTreeWithEdges n × Fin (2 * n + 1) × Fin (2 * n + 1))) ≤
        ENNReal.ofReal (C₁ * Real.sqrt ((r : ℝ) / (n : ℝ))) *
          ∑ m ∈ Finset.range (n + 1),
            ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) *
              ∫⁻ y, f y.1.1 y.2
                ∂(uniformLaw (IncrementTreeWithEdges m × Fin (2 * m + 1)) :
                  Measure (IncrementTreeWithEdges m × Fin (2 * m + 1))))
    {n r : ℕ} {ρ : ℝ} (hn : 1 ≤ n) (_hρ : 0 < ρ) (hr : 1 ≤ r)
    (hrge : 2 * (n : ℝ) * ρ ≤ (r : ℝ)) (f : (RemovalTriple × I) →ᵇ ℝ≥0) :
    ∫⁻ x in {x : RemovalState | |(x.1.2.1 : ℝ) - (x.2.1.2.2 : ℝ)| < ρ},
        (f x.2.2 : ℝ≥0∞) ∂(removalLaw n : Measure RemovalState) ≤
      ∑' m, (if m ≤ n then
        ENNReal.ofReal (C₁ * Real.sqrt ((r : ℝ) / (n : ℝ)) /
          Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) else 0) *
        ∫⁻ y, (f y : ℝ≥0∞) ∂(cornerTripleLaw m : Measure (RemovalTriple × I)) := by
  let U : Set RemovalState := {x | |(x.1.2.1 : ℝ) - (x.2.1.2.2 : ℝ)| < ρ}
  have hUopen : IsOpen U := by
    have hkcont : Continuous (fun x : RemovalState => (x.1.2.1 : ℝ)) := by fun_prop
    have hbcont : Continuous (fun x : RemovalState => (x.2.1.2.2 : ℝ)) := by fun_prop
    have hcont : Continuous (fun x : RemovalState => |(x.1.2.1 : ℝ) - (x.2.1.2.2 : ℝ)|) :=
      continuous_abs.comp (hkcont.sub hbcont)
    simpa [U, Set.preimage, Set.mem_Iio] using isOpen_Iio.preimage hcont
  let fE : RemovalTriple × I → ℝ≥0∞ := fun y => (f y : ℝ≥0∞)
  have hfE_meas : Measurable fE :=
    (ENNReal.continuous_coe.comp f.continuous).measurable
  have hmeas_proj : Measurable (fun x : RemovalState => x.2.2) :=
    measurable_snd.comp measurable_snd
  have hset_map : ∫⁻ x in U, fE x.2.2 ∂(removalLaw n : Measure RemovalState) =
      ∫⁻ y in (removalMap n) ⁻¹' U, fE (removalMap n y).2.2
        ∂(markedLaw n : Measure (MarkedTree n)) := by
    change ∫⁻ x in U, fE x.2.2 ∂((markedLaw n : Measure (MarkedTree n)).map
        (removalMap n)) = _
    exact setLIntegral_map hUopen.measurableSet (hfE_meas.comp hmeas_proj)
      (removalMap_measurable n)
  let ψ : IncrementTree → ℕ → ℝ≥0∞ := fun T₀ p =>
    fE (IncrementTreeWithEdges.scaledTriple (n := T₀.numNodes) ⟨T₀, rfl⟩,
      cornerTime T₀.numNodes p)
  have hle_sup : ∀ x : MarkedTree n,
      U.indicator (fun x => fE x.2.2) (removalMap n x) ≤
        (⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
          (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
            |(x.2.1 : ℤ) - b| ≤ r), ψ T₀ p) := by
    intro x
    by_cases hxU : removalMap n x ∈ U
    · rw [Set.indicator_of_mem hxU]
      let d := graftData n x
      let T₀ := d.1
      let J := d.2.1
      let p := d.2.2.1
      let b := d.2.2.2
      have hspec : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 :=
        graftData_spec n x
      have hk_le : (x.2.1 : ℕ) ≤ 2 * n := by
        have h := x.2.1.isLt
        omega
      have hv_le : (x.2.2 : ℕ) ≤ 2 * n := by
        have h := x.2.2.isLt
        omega
      have hb_le : b ≤ 2 * n := by
        have h := hspec.mem_uIcc
        rw [Set.mem_uIcc] at h
        omega
      have hcorner_lt : |(cornerTime n (x.2.1 : ℕ) : ℝ) - (cornerTime n b : ℝ)| < ρ := by
        have h := hxU
        simpa [U, removalMap, d, T₀, J, p, b] using h
      have hdiff : |(x.2.1 : ℤ) - (b : ℤ)| ≤ r :=
        abs_sub_int_le_of_cornerTime_lt hn hk_le hb_le hrge hcorner_lt
      have hgraft : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
          |(x.2.1 : ℤ) - b| ≤ r := ⟨hspec, hdiff⟩
      have hfun : fE (removalMap n x).2.2 = ψ T₀ p := by
        simp [fE, ψ, removalMap, graftBaseTriple, d, T₀, p]
      rw [hfun]
      let P : IncrementTree → IncrementTree → ℕ → ℕ → Prop := fun T₀ J p b =>
        IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
          |(x.2.1 : ℤ) - b| ≤ r
      have hP : ψ T₀ p ≤ ⨆ (_ : P T₀ J p b), ψ T₀ p :=
        le_iSup (fun _ : P T₀ J p b => ψ T₀ p) hgraft
      have hb : ψ T₀ p ≤ ⨆ (b' : ℕ) (_ : P T₀ J p b'), ψ T₀ p :=
        hP.trans (le_iSup (fun b' : ℕ => ⨆ (_ : P T₀ J p b'), ψ T₀ p) b)
      have hp : ψ T₀ p ≤ ⨆ (p' : ℕ) (b' : ℕ) (_ : P T₀ J p' b'), ψ T₀ p' :=
        hb.trans (le_iSup (fun p' : ℕ =>
          ⨆ (b' : ℕ) (_ : P T₀ J p' b'), ψ T₀ p') p)
      have hJ : ψ T₀ p ≤ ⨆ (J' : IncrementTree) (p' : ℕ) (b' : ℕ)
          (_ : P T₀ J' p' b'), ψ T₀ p' :=
        hp.trans (le_iSup (fun J' : IncrementTree =>
          ⨆ (p' : ℕ) (b' : ℕ) (_ : P T₀ J' p' b'), ψ T₀ p') J)
      have hT : ψ T₀ p ≤ ⨆ (T₀' : IncrementTree) (J' : IncrementTree) (p' : ℕ) (b' : ℕ)
          (_ : P T₀' J' p' b'), ψ T₀' p' :=
        hJ.trans (le_iSup (fun T₀' : IncrementTree =>
          ⨆ (J' : IncrementTree) (p' : ℕ) (b' : ℕ)
            (_ : P T₀' J' p' b'), ψ T₀' p') T₀)
      simpa [P] using hT
    · rw [Set.indicator_of_notMem hxU]
      exact bot_le
  have hint_le :
      ∫⁻ y in (removalMap n) ⁻¹' U, fE (removalMap n y).2.2
        ∂(markedLaw n : Measure (MarkedTree n)) ≤
      ∫⁻ x : MarkedTree n, (⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
          (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
            |(x.2.1 : ℤ) - b| ≤ r), ψ T₀ p)
        ∂(markedLaw n : Measure (MarkedTree n)) := by
    rw [← lintegral_indicator (hUopen.measurableSet.preimage (removalMap_measurable n))]
    apply lintegral_mono
    intro x
    by_cases hx : removalMap n x ∈ U
    · simpa [Set.indicator, hx] using hle_sup x
    · simp [Set.indicator, hx]
  have hmarked_eq :
      (markedLaw n : Measure (MarkedTree n)) =
        (uniformLaw (IncrementTreeWithEdges n × Fin (2 * n + 1) ×
          Fin (2 * n + 1)) : Measure (IncrementTreeWithEdges n × Fin (2 * n + 1) ×
          Fin (2 * n + 1))) := rfl
  rw [hmarked_eq] at hint_le
  have hbound := hC₁ n r hn hr ψ
  have hinner : ∀ m : ℕ,
      ∫⁻ y : IncrementTreeWithEdges m × Fin (2 * m + 1), ψ y.1.1 y.2
        ∂(uniformLaw (IncrementTreeWithEdges m × Fin (2 * m + 1)) :
          Measure (IncrementTreeWithEdges m × Fin (2 * m + 1))) =
      ∫⁻ z, fE z ∂(cornerTripleLaw m : Measure (RemovalTriple × I)) := by
    intro m
    have hψ_eq : (fun y : IncrementTreeWithEdges m × Fin (2 * m + 1) =>
        ψ y.1.1 y.2) = fun y => fE (y.1.scaledTriple, cornerTime m y.2) := by
      funext y
      rcases y with ⟨⟨T, hT⟩, k⟩
      subst hT
      rfl
    have hmap_meas : Measurable (fun y : IncrementTreeWithEdges m × Fin (2 * m + 1) =>
        (y.1.scaledTriple, cornerTime m y.2)) := measurable_of_countable _
    rw [hψ_eq]
    calc ∫⁻ y : IncrementTreeWithEdges m × Fin (2 * m + 1),
          fE (y.1.scaledTriple, cornerTime m y.2)
          ∂(uniformLaw (IncrementTreeWithEdges m × Fin (2 * m + 1)) :
            Measure (IncrementTreeWithEdges m × Fin (2 * m + 1)))
        = ∫⁻ z, fE z
            ∂((uniformLaw (IncrementTreeWithEdges m × Fin (2 * m + 1)) :
              Measure (IncrementTreeWithEdges m × Fin (2 * m + 1))).map
                (fun y : IncrementTreeWithEdges m × Fin (2 * m + 1) =>
                  (y.1.scaledTriple, cornerTime m y.2))) := by
            exact (lintegral_map hfE_meas hmap_meas).symm
      _ = ∫⁻ z, fE z ∂(cornerTripleLaw m : Measure (RemovalTriple × I)) := rfl
  have hsupp : ∀ m ∉ Finset.range (n + 1),
      (if m ≤ n then ENNReal.ofReal (C₁ * Real.sqrt ((r : ℝ) / (n : ℝ)) /
        Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) else 0) *
        ∫⁻ z, fE z ∂(cornerTripleLaw m : Measure (RemovalTriple × I)) = 0 := by
    intro m hm
    have hnot : ¬ m ≤ n := by
      simp only [Finset.mem_range, not_lt] at hm
      omega
    rw [ite_eq_right hnot, zero_mul]
  have hsum_eq_mix :
      ENNReal.ofReal (C₁ * Real.sqrt ((r : ℝ) / (n : ℝ))) *
          ∑ m ∈ Finset.range (n + 1),
            ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) *
              ∫⁻ z, fE z ∂(cornerTripleLaw m : Measure (RemovalTriple × I))
        = ∑ m ∈ Finset.range (n + 1),
            (if m ≤ n then ENNReal.ofReal (C₁ * Real.sqrt ((r : ℝ) / (n : ℝ)) /
              Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) else 0) *
              ∫⁻ z, fE z ∂(cornerTripleLaw m : Measure (RemovalTriple × I)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [ite_eq_left hmle]
    let a : ℝ := C₁ * Real.sqrt ((r : ℝ) / (n : ℝ))
    have hmleR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmle
    have hDpos : 0 < Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1)) := by
      apply Real.sqrt_pos.2
      nlinarith
    have hof : ENNReal.ofReal (a / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) =
        ENNReal.ofReal a * ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) := by
      calc ENNReal.ofReal (a / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1)))
          = ENNReal.ofReal (a * (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1)))) := by
              congr 1
              rw [div_eq_mul_inv, one_div]
        _ = ENNReal.ofReal a *
              ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) :=
              ENNReal.ofReal_mul' (by positivity)
    rw [hof]
    rw [mul_assoc]
  rw [tsum_eq_sum (s := Finset.range (n + 1)) hsupp]
  calc ∫⁻ x in {x : RemovalState | |(x.1.2.1 : ℝ) - (x.2.1.2.2 : ℝ)| < ρ},
        fE x.2.2 ∂(removalLaw n : Measure RemovalState)
      = ∫⁻ y in (removalMap n) ⁻¹' U, fE (removalMap n y).2.2
          ∂(markedLaw n : Measure (MarkedTree n)) := hset_map
    _ ≤ ∫⁻ x : MarkedTree n, (⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
          (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
            |(x.2.1 : ℤ) - b| ≤ r), ψ T₀ p)
          ∂(markedLaw n : Measure (MarkedTree n)) := hint_le
    _ ≤ ENNReal.ofReal (C₁ * Real.sqrt ((r : ℝ) / (n : ℝ))) *
          ∑ m ∈ Finset.range (n + 1),
            ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) *
              ∫⁻ y, ψ y.1.1 y.2
                ∂(uniformLaw (IncrementTreeWithEdges m × Fin (2 * m + 1)) :
                  Measure (IncrementTreeWithEdges m × Fin (2 * m + 1))) := by
          rw [hmarked_eq]
          exact hbound
    _ = ENNReal.ofReal (C₁ * Real.sqrt ((r : ℝ) / (n : ℝ))) *
          ∑ m ∈ Finset.range (n + 1),
            ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) *
              ∫⁻ z, fE z ∂(cornerTripleLaw m : Measure (RemovalTriple × I)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          rw [hinner m]
    _ = ∑ m ∈ Finset.range (n + 1),
          (if m ≤ n then ENNReal.ofReal (C₁ * Real.sqrt ((r : ℝ) / (n : ℝ)) /
            Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - m + 1))) else 0) *
            ∫⁻ z, fE z ∂(cornerTripleLaw m : Measure (RemovalTriple × I)) := hsum_eq_mix

private lemma exists_domination
    {nseq : ℕ → ℕ} (hnmono : StrictMono nseq)
    {Q : ProbabilityMeasure RemovalState}
    (hQlim : Tendsto (fun j => removalLaw (nseq j)) atTop (𝓝 Q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ →
      ∀ g : (RemovalTriple × I) → ℝ≥0∞, Measurable g → ∀ B : ℝ≥0∞,
        (∀ π' : ProbabilityMeasure RemovalTriple, IsScaledTripleLimit π' →
          ∫⁻ y, g y ∂((π' : Measure RemovalTriple).prod (volume : Measure I)) ≤ B) →
        ∫⁻ x in {x : RemovalState | |(x.1.2.1 : ℝ) - (x.2.1.2.2 : ℝ)| < ρ},
            g x.2.2 ∂(Q : Measure RemovalState) ≤
          ENNReal.ofReal (C * Real.sqrt ρ) * B := by
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := exists_lintegral_iSup_isGraftAt_le_nonneg
  refine ⟨12 * C₁, by positivity, fun ρ hρ g hg B hB => ?_⟩
  let U : Set RemovalState := {x | |(x.1.2.1 : ℝ) - (x.2.1.2.2 : ℝ)| < ρ}
  have hUopen : IsOpen U := by
    have hkcont : Continuous (fun x : RemovalState => (x.1.2.1 : ℝ)) := by fun_prop
    have hbcont : Continuous (fun x : RemovalState => (x.2.1.2.2 : ℝ)) := by fun_prop
    have hcont : Continuous (fun x : RemovalState => |(x.1.2.1 : ℝ) - (x.2.1.2.2 : ℝ)|) :=
      continuous_abs.comp (hkcont.sub hbcont)
    simpa [U, Set.preimage, Set.mem_Iio] using isOpen_Iio.preimage hcont
  let proj : RemovalState → RemovalTriple × I := fun x => x.2.2
  have hproj_meas : Measurable proj := measurable_snd.comp measurable_snd
  let Q' : Measure (RemovalTriple × I) := ((Q : Measure RemovalState).restrict U).map proj
  have : IsFiniteMeasure Q' := inferInstance
  have hQ'lintegral : ∀ (g' : (RemovalTriple × I) → ℝ≥0∞), Measurable g' →
      ∫⁻ y, g' y ∂Q' = ∫⁻ x in U, g' x.2.2 ∂(Q : Measure RemovalState) := by
    intro g' hg'
    dsimp [Q', proj]
    rw [lintegral_map hg' hproj_meas]
  let N0 : ℕ := max 1 ⌈(1 / (2 * ρ))⌉₊
  have hN0_pos : 1 ≤ N0 := le_max_left _ _
  have hN0_ge : (1 / (2 * ρ) : ℝ) ≤ (N0 : ℝ) := by
    have hceil : (1 / (2 * ρ) : ℝ) ≤ (⌈(1 / (2 * ρ))⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈(1 / (2 * ρ))⌉₊ : ℝ) ≤ (N0 : ℝ) := by
      exact_mod_cast le_max_right 1 ⌈(1 / (2 * ρ))⌉₊
    linarith
  obtain ⟨j0, hj0⟩ :=
    (hnmono.tendsto_atTop.eventually_ge_atTop N0).exists_forall_of_atTop
  let r : ℕ → ℕ := fun j => ⌈(2 * (nseq j : ℝ) * ρ)⌉₊
  let w : ℕ → ℕ → ℝ≥0∞ := fun j m =>
    if j0 ≤ j then
      if m ≤ nseq j then
        ENNReal.ofReal (C₁ * Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) /
          Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1)))
      else 0
    else 0
  let W : ℝ≥0∞ := ENNReal.ofReal (12 * C₁ * Real.sqrt ρ)
  have hW_top : W ≠ ∞ := ENNReal.ofReal_ne_top
  have hnj_ge : ∀ j, j0 ≤ j → N0 ≤ nseq j := hj0
  have h_npos : ∀ j, j0 ≤ j → 1 ≤ nseq j := fun j hj => le_trans hN0_pos (hnj_ge j hj)
  have h_nre : ∀ j, j0 ≤ j → (1 : ℝ) ≤ (nseq j : ℝ) := by
    intro j hj
    exact_mod_cast h_npos j hj
  have h_n_ge_inv : ∀ j, j0 ≤ j → 1 / (2 * ρ) ≤ (nseq j : ℝ) := by
    intro j hj
    exact le_trans hN0_ge (by exact_mod_cast hnj_ge j hj)
  have h_rpos : ∀ j, j0 ≤ j → 1 ≤ r j := by
    intro j hj
    apply Nat.one_le_ceil_iff.mpr
    have hnpos : (0 : ℝ) < (nseq j : ℝ) := lt_of_lt_of_le zero_lt_one (h_nre j hj)
    positivity
  have h_r_le : ∀ j, j0 ≤ j → (r j : ℝ) ≤ 2 * (nseq j : ℝ) * ρ + 1 := by
    intro j hj
    dsimp [r]
    have h := Nat.ceil_lt_add_one (a := 2 * (nseq j : ℝ) * ρ)
      (by have := h_nre j hj; positivity)
    linarith
  have h_ratio_le : ∀ j, j0 ≤ j → (r j : ℝ) / (nseq j : ℝ) ≤ 4 * ρ := by
    intro j hj
    have hnpos : 0 < (nseq j : ℝ) := lt_of_lt_of_le zero_lt_one (h_nre j hj)
    have hrle := h_r_le j hj
    have hge := h_n_ge_inv j hj
    have h2ρ : 0 < 2 * ρ := by linarith
    have hprod : 1 ≤ (2 * ρ) * (nseq j : ℝ) := by
      have := (div_le_iff₀ h2ρ).1 hge
      linarith
    have hinv : 1 / (nseq j : ℝ) ≤ 2 * ρ := by
      rw [div_le_iff₀ hnpos]
      linarith
    calc (r j : ℝ) / (nseq j : ℝ)
        ≤ (2 * (nseq j : ℝ) * ρ + 1) / (nseq j : ℝ) := by gcongr
      _ = 2 * ρ + 1 / (nseq j : ℝ) := by
          field_simp [hnpos.ne']
      _ ≤ 4 * ρ := by linarith
  have h_sqrt_le : ∀ j, j0 ≤ j →
      Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) ≤ 2 * Real.sqrt ρ := by
    intro j hj
    calc Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) ≤ Real.sqrt (4 * ρ) :=
          Real.sqrt_le_sqrt (h_ratio_le j hj)
      _ = 2 * Real.sqrt ρ := by
          rw [show (4 : ℝ) * ρ = (2 : ℝ) ^ 2 * ρ by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hWsum : ∀ j, ∑' m, w j m ≤ W := by
    intro j
    by_cases hj : j0 ≤ j
    · have hsupp : ∀ m ∉ Finset.range (nseq j + 1), w j m = 0 := by
        intro m hm
        have hnot : ¬ m ≤ nseq j := by
          simp only [Finset.mem_range, not_lt] at hm
          omega
        simp [w, hj, hnot]
      rw [tsum_eq_sum (s := Finset.range (nseq j + 1)) hsupp]
      have hsum_eq : ∑ m ∈ Finset.range (nseq j + 1), w j m =
          ∑ m ∈ Finset.range (nseq j + 1), ENNReal.ofReal
            ((C₁ * Real.sqrt ((r j : ℝ) / (nseq j : ℝ))) /
              Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1))) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hmle : m ≤ nseq j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp [w, hj, hmle]
      calc ∑ m ∈ Finset.range (nseq j + 1), w j m
          = ∑ m ∈ Finset.range (nseq j + 1), ENNReal.ofReal
              ((C₁ * Real.sqrt ((r j : ℝ) / (nseq j : ℝ))) /
                Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1))) := hsum_eq
        _ ≤ ENNReal.ofReal
              (6 * (C₁ * Real.sqrt ((r j : ℝ) / (nseq j : ℝ)))) :=
            sum_ofReal_weight_le_six (nseq j) _
              (mul_nonneg hC₁_nonneg (Real.sqrt_nonneg _))
        _ ≤ W := by
            apply ENNReal.ofReal_le_ofReal
            have hmul : C₁ * Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) ≤
                C₁ * (2 * Real.sqrt ρ) :=
              mul_le_mul_of_nonneg_left (h_sqrt_le j hj) hC₁_nonneg
            have h6 : 6 * (C₁ * Real.sqrt ((r j : ℝ) / (nseq j : ℝ))) ≤
                6 * (C₁ * (2 * Real.sqrt ρ)) := by gcongr
            calc 6 * (C₁ * Real.sqrt ((r j : ℝ) / (nseq j : ℝ)))
                ≤ 6 * (C₁ * (2 * Real.sqrt ρ)) := h6
              _ = 12 * C₁ * Real.sqrt ρ := by ring
    · have hzero : ∀ m, w j m = 0 := by intro m; simp [w, hj]
      have htsum : ∑' m, w j m = 0 := by simp [hzero]
      rw [htsum]
      exact zero_le
  have hw : ∀ m, Tendsto (fun j => w j m) atTop (𝓝 0) := by
    intro m
    have hbase := tendsto_ofReal_weight_zero (nseq := nseq) hnmono.tendsto_atTop
      hC₁_nonneg hρ r (eventually_atTop.2 ⟨j0, fun j hj => h_ratio_le j hj⟩) m
    have hev : ∀ᶠ j in atTop, w j m =
        ENNReal.ofReal (C₁ * Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) /
          Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1))) := by
      filter_upwards [eventually_ge_atTop j0, hnmono.tendsto_atTop.eventually_ge_atTop m]
        with j hj hml
      simp [w, hj, hml]
    exact hbase.congr' (hev.mono fun j h => h.symm)
  have hQ : ∀ f : (RemovalTriple × I) →ᵇ ℝ≥0,
      ∫⁻ y, (f y : ℝ≥0∞) ∂Q' ≤
        atTop.liminf (fun j => ∑' m, w j m * ∫⁻ y, (f y : ℝ≥0∞)
          ∂(cornerTripleLaw m : Measure (RemovalTriple × I))) := by
    intro f
    let fE : RemovalTriple × I → ℝ≥0∞ := fun y => (f y : ℝ≥0∞)
    have hfE_meas : Measurable fE :=
      (ENNReal.continuous_coe.comp f.continuous).measurable
    let F : RemovalState → ℝ := fun x => (f x.2.2 : ℝ)
    have hproj_cont : Continuous proj := continuous_snd.comp continuous_snd
    have hFcont : Continuous F := NNReal.continuous_coe.comp (f.continuous.comp hproj_cont)
    have hFnn : ∀ x, 0 ≤ F x := fun x => NNReal.coe_nonneg _
    have hF_eq : (fun x : RemovalState => ENNReal.ofReal (F x)) =
        fun x => fE x.2.2 := by
      funext x
      exact (ENNReal.coe_nnreal_eq (f x.2.2)).symm
    have hlim_fun : (fun j => ∫⁻ x in U, ENNReal.ofReal (F x)
          ∂(removalLaw (nseq j) : Measure RemovalState)) =
        fun j => ∫⁻ x in U, fE x.2.2
          ∂(removalLaw (nseq j) : Measure RemovalState) := by
      funext j
      rw [hF_eq]
    have hlim_event : ∀ᶠ j in atTop,
        (∫⁻ x in U, fE x.2.2 ∂(removalLaw (nseq j) : Measure RemovalState)) ≤
        (∑' m, w j m * ∫⁻ y, fE y
          ∂(cornerTripleLaw m : Measure (RemovalTriple × I))) := by
      filter_upwards [eventually_ge_atTop j0] with j hj
      have hn1 : 1 ≤ nseq j := h_npos j hj
      have hr1 : 1 ≤ r j := h_rpos j hj
      have hrge : 2 * (nseq j : ℝ) * ρ ≤ (r j : ℝ) := by
        dsimp [r]
        exact Nat.le_ceil _
      have hpoint := removalLaw_setIntegral_weighted_le (C₁ := C₁) hC₁
        (n := nseq j) (r := r j) (ρ := ρ) hn1 hρ hr1 hrge f
      have hw_eq : ∀ m, w j m =
          (if m ≤ nseq j then ENNReal.ofReal (C₁ * Real.sqrt ((r j : ℝ) / (nseq j : ℝ)) /
            Real.sqrt (((m : ℝ) + 1) * ((nseq j : ℝ) - m + 1))) else 0) := by
        intro m
        simp [w, hj]
      simp_rw [hw_eq]
      exact hpoint
    have hlim_le :
        atTop.liminf (fun j => ∫⁻ x in U, fE x.2.2
          ∂(removalLaw (nseq j) : Measure RemovalState)) ≤
        atTop.liminf (fun j => ∑' m, w j m * ∫⁻ y, fE y
          ∂(cornerTripleLaw m : Measure (RemovalTriple × I))) := by
      apply Filter.liminf_le_liminf
      · exact hlim_event
      · exact ⟨0, Eventually.of_forall fun _ => zero_le⟩
      · exact ⟨⊤, fun _ _ => le_top⟩
    calc ∫⁻ y, fE y ∂Q'
        = ∫⁻ x in U, fE x.2.2 ∂(Q : Measure RemovalState) := hQ'lintegral fE hfE_meas
      _ = ∫⁻ x in U, ENNReal.ofReal (F x) ∂(Q : Measure RemovalState) := by rw [hF_eq]
      _ ≤ atTop.liminf (fun j => ∫⁻ x in U, ENNReal.ofReal (F x)
            ∂(removalLaw (nseq j) : Measure RemovalState)) :=
            setLIntegral_le_liminf_of_tendsto hQlim hUopen hFcont hFnn
      _ = atTop.liminf (fun j => ∫⁻ x in U, fE x.2.2
            ∂(removalLaw (nseq j) : Measure RemovalState)) := by rw [hlim_fun]
      _ ≤ atTop.liminf (fun j => ∑' m, w j m * ∫⁻ y, fE y
            ∂(cornerTripleLaw m : Measure (RemovalTriple × I))) := hlim_le
  have hB' : ∀ q : ProbabilityMeasure (RemovalTriple × I),
      MapClusterPt q atTop cornerTripleLaw →
        ∫⁻ y, g y ∂(q : Measure (RemovalTriple × I)) ≤ B := by
    intro q hq
    obtain ⟨π', hπ', hqeq⟩ := exists_isScaledTripleLimit_of_mapClusterPt hq
    have h := hB π' hπ'
    simpa [hqeq] using h
  have hmixture := lintegral_le_of_forall_mapClusterPt
    (p := cornerTripleLaw) isTightMeasureSet_range_cornerTripleLaw hw hW_top hWsum hQ hg hB'
  rw [← hQ'lintegral g hg]
  simpa [W] using hmixture

/-- **A limit of trees with a part removed at random.** Let `(e, z, D)` be a limit of the
rescaled contour, labels and distances of uniform trees, and let `k` and `v` be independent
uniform times. On some probability space there are times `β₁`, `β₂` and `b`, and a triple
`x₀` of a contour, labels and distances with a time `u`, that satisfy the relations of a
removal. On the event that `|k - b| < ρ`, the integral of a nonnegative function of `(x₀, u)` is at
most a constant times `√ρ` times any common bound for its integrals under the limits of uniform
trees with an independent uniform time. -/
theorem IsScaledTripleLimit.exists_isRemoval
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∃ Q : ProbabilityMeasure (((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I × I) ×
        (I × I × I) × (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I),
      (Q : Measure (((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I × I) ×
        (I × I × I) × (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I)).map Prod.fst =
        ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
          (volume : Measure (I × I))) ∧
      (∀ᵐ x ∂(Q : Measure (((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I × I) ×
        (I × I × I) × (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I)),
        IsRemoval x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2
          x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1.2.1 x.2.2.1.2.2 x.2.2.2) ∧
      ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ →
        ∀ g : ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I) → ℝ≥0∞,
          Measurable g → ∀ B : ℝ≥0∞,
            (∀ π' : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
              IsScaledTripleLimit π' →
              ∫⁻ y, g y ∂((π' : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
                (volume : Measure I)) ≤ B) →
            ∫⁻ x in {x | |(x.1.2.1 : ℝ) - (x.2.1.2.2 : ℝ)| < ρ}, g x.2.2
              ∂(Q : Measure (((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I × I) ×
                (I × I × I) × (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I)) ≤
              ENNReal.ofReal (C * Real.sqrt ρ) * B := by
  obtain ⟨φ, hφ_mono, hπlim0⟩ := h
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := exists_lintegral_iSup_isGraftAt_le_nonneg
  have hT_tight := isTightMeasureSet_range_scaledTripleLaw
  have hbase_tight := isTightMeasureSet_range_succ_baseTripleLaw hC₁_nonneg hC₁
  have hq_tight := isTightMeasureSet_range_removalLaw hT_tight hbase_tight
  let S : Set (ProbabilityMeasure RemovalState) := Set.range fun j => removalLaw (φ j)
  have htightS : IsTightMeasureSet
      {((μ : ProbabilityMeasure RemovalState) : Measure RemovalState) | μ ∈ S} := by
    refine hq_tight.subset ?_
    rintro μ ⟨ν, hνS, rfl⟩
    obtain ⟨j, rfl⟩ := hνS
    exact ⟨φ j, rfl⟩
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htightS
  obtain ⟨Q, -, ψ, hψ_mono, hQsub⟩ :=
    hcomp.tendsto_subseq (fun j => subset_closure (Set.mem_range_self j))
  have hQlim : Tendsto (fun j => removalLaw (φ (ψ j))) atTop (𝓝 Q) := by
    simpa [Function.comp_def] using hQsub
  let nseq : ℕ → ℕ := fun j => φ (ψ j)
  have hnseq_mono : StrictMono nseq := hφ_mono.comp hψ_mono
  have hnseq_top : Tendsto nseq atTop atTop := hnseq_mono.tendsto_atTop
  have hπlim : Tendsto (fun j => scaledTripleLaw (nseq j)) atTop (𝓝 π) := by
    have h := hπlim0.comp hψ_mono.tendsto_atTop
    simpa [Function.comp_def, nseq] using h
  have hpair_formula : Tendsto (fun j =>
      (uniformLaw (IncrementTreeWithEdges (nseq j) × Fin (2 * nseq j + 1) ×
        Fin (2 * nseq j + 1))).map
        fun y => (y.1.scaledTriple, cornerTime (nseq j) (y.2.1 : ℕ),
          cornerTime (nseq j) (y.2.2 : ℕ)))
      atTop (𝓝 (Q.map Prod.fst)) := by
    have hpair_lim : Tendsto (fun j =>
        ((removalLaw (nseq j)).map Prod.fst : ProbabilityMeasure (RemovalTriple × I × I)))
        atTop (𝓝 (Q.map Prod.fst)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun j => removalLaw (nseq j)) Q hQlim continuous_fst
    refine hpair_lim.congr fun j => ?_
    have hj := removalLaw_map_fst (nseq j)
    simpa [markedLaw, MarkedTree] using hj
  have hmarg := eq_prod_volume_of_tendsto_map_cornerTime hnseq_top hπlim hpair_formula
  have hfirst : (Q : Measure RemovalState).map Prod.fst =
      (π : Measure RemovalTriple).prod (volume : Measure (I × I)) := by
    simpa [ProbabilityMeasure.toMeasure_map] using hmarg
  have hrem_ae := ae_isRemoval_of_tendsto_removalLaw hnseq_mono hQlim
  obtain ⟨C, hC_nonneg, hdom⟩ := exists_domination hnseq_mono hQlim
  refine ⟨Q, hfirst, hrem_ae, C, fun ρ hρ g hg B hB => ?_⟩
  exact hdom ρ hρ g hg B hB

end BrownianMap

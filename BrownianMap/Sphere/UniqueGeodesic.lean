/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.PseudometricCode
public import BrownianMap.Geometry.SimpleGeodesic

/-!
# One geodesic between almost all pairs of points

In a compact metric space, the pairs `(x, y)` with two different points between `x` and `y` at the
same distance from `x` form a countable union of closed sets. A property of almost all pairs of
times therefore gives, for a geodesic coded space, a property of almost all pairs of points.
-/

@[expose] public section

open MeasureTheory Set
open scoped unitInterval

namespace BrownianMap

/-- In a geodesic space, if a point between `x` and `y` is determined by its distance to `x`, then
there is one geodesic from `x` to `y`. -/
theorem exists_unique_geodesic_of_forall_eq {M : Type*} [MetricSpace M] (hM : HasGeodesics M)
    {x y : M} (h : ∀ a b : M, dist x a = dist x b → dist x a + dist a y = dist x y →
      dist x b + dist b y = dist x y → a = b) :
    ∃ γ, IsGeodesicBetween x y γ ∧
      ∀ γ', IsGeodesicBetween x y γ' → EqOn γ' γ (Icc 0 (dist x y)) := by
  have key {γ : ℝ → M} (hγ : IsGeodesicBetween x y γ) {r : ℝ} (hr : r ∈ Icc 0 (dist x y)) :
      dist x (γ r) = r ∧ dist (γ r) y = dist x y - r := by
    obtain ⟨hpath, h₀, h₁⟩ := hγ
    have hleft := hpath 0 ⟨le_rfl, dist_nonneg⟩ r hr
    have hright := hpath r hr (dist x y) ⟨dist_nonneg, le_rfl⟩
    rw [h₀, zero_sub, abs_neg, abs_of_nonneg hr.1] at hleft
    rw [h₁, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr.2)] at hright
    exact ⟨hleft, hright⟩
  obtain ⟨γ, hγ⟩ := hM x y
  refine ⟨γ, hγ, fun γ' hγ' r hr => ?_⟩
  obtain ⟨h₁, h₂⟩ := key hγ hr
  obtain ⟨h₁', h₂'⟩ := key hγ' hr
  exact h _ _ (h₁'.trans h₁.symm) (by linarith) (by linarith)

/-- In a compact metric space, the pairs `(x, y)` for which the points between `x` and `y` are
determined by their distances to `x` form a measurable set: its complement is a countable union of
closed sets. -/
theorem measurableSet_forall_eq_of_dist_add_eq {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] :
    MeasurableSet {q : M × M | ∀ a b : M, dist q.1 a = dist q.1 b →
      dist q.1 a + dist a q.2 = dist q.1 q.2 → dist q.1 b + dist b q.2 = dist q.1 q.2 → a = b} := by
  have : SecondCountableTopology M := UniformSpace.secondCountable_of_separable M
  let F : ℕ → Set ((M × M) × M × M) := fun n => {x | dist x.1.1 x.2.1 = dist x.1.1 x.2.2 ∧
    dist x.1.1 x.2.1 + dist x.2.1 x.1.2 = dist x.1.1 x.1.2 ∧
      dist x.1.1 x.2.2 + dist x.2.2 x.1.2 = dist x.1.1 x.1.2 ∧
        1 / ((n : ℝ) + 1) ≤ dist x.2.1 x.2.2}
  have hd (n : ℕ) : IsClosed {x : (M × M) × M × M | 1 / ((n : ℝ) + 1) ≤ dist x.2.1 x.2.2} :=
    isClosed_le continuous_const (by fun_prop)
  have hF (n : ℕ) : IsClosed (F n) :=
    (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter (hd n)))
  have h : {q : M × M | ∀ a b : M, dist q.1 a = dist q.1 b →
      dist q.1 a + dist a q.2 = dist q.1 q.2 → dist q.1 b + dist b q.2 = dist q.1 q.2 → a = b} =
      (⋃ n, Prod.fst '' F n)ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    constructor
    · rintro hq n ⟨q', a, b⟩ ⟨h₁, h₂, h₃, h₄⟩ rfl
      have hab := hq a b h₁ h₂ h₃
      simp only [hab, dist_self] at h₄
      exact absurd h₄ (not_le.2 (by positivity))
    · intro hq a b h₁ h₂ h₃
      by_contra hab
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hab)
      exact hq n (q, a, b) ⟨h₁, h₂, h₃, hn.le⟩ rfl
  rw [h]
  refine (MeasurableSet.iUnion fun n => ?_).compl
  exact (isClosedMap_fst_of_compactSpace _ (hF n)).measurableSet

/-- Suppose that a coded space is geodesic and that, for almost all pairs of times, two times
between them at the same distance from the first code the same point. Then almost all pairs of
points are joined by one geodesic. -/
theorem PseudometricCode.ae_exists_unique_geodesic (c : PseudometricCode)
    (hc : HasGeodesics c.Quotient)
    (h : ∀ᵐ p ∂(volume : Measure (I × I)), ∀ v w : I, c.1 (p.1, v) = c.1 (p.1, w) →
      c.1 (p.1, v) + c.1 (v, p.2) = c.1 p → c.1 (p.1, w) + c.1 (w, p.2) = c.1 p → c.1 (v, w) = 0) :
    ∀ᵐ (q : c.Quotient × c.Quotient)
        ∂((c.mass : Measure c.Quotient).prod (c.mass : Measure c.Quotient)),
      ∃ γ, IsGeodesicBetween q.1 q.2 γ ∧
        ∀ γ', IsGeodesicBetween q.1 q.2 γ' → EqOn γ' γ (Icc 0 (dist q.1 q.2)) := by
  have hm := c.continuous_proj.measurable
  have hprod : (c.mass : Measure c.Quotient).prod (c.mass : Measure c.Quotient) =
      (volume : Measure (I × I)).map (Prod.map c.proj c.proj) :=
    Measure.map_prod_map (volume : Measure I) (volume : Measure I) hm hm
  rw [hprod]
  have hae : ∀ᵐ (q : c.Quotient × c.Quotient) ∂(volume : Measure (I × I)).map
      (Prod.map c.proj c.proj), ∀ a b, dist q.1 a = dist q.1 b →
        dist q.1 a + dist a q.2 = dist q.1 q.2 → dist q.1 b + dist b q.2 = dist q.1 q.2 →
          a = b := by
    refine (ae_map_iff (hm.prodMap hm).aemeasurable measurableSet_forall_eq_of_dist_add_eq).2 ?_
    filter_upwards [h] with p hp a b
    obtain ⟨v, rfl⟩ := c.proj_surjective a
    obtain ⟨w, rfl⟩ := c.proj_surjective b
    intro h₁ h₂ h₃
    exact c.proj_eq_proj_iff.2 (hp v w h₁ h₂ h₃)
  filter_upwards [hae] with q hq
  exact exists_unique_geodesic_of_forall_eq hc hq

end BrownianMap

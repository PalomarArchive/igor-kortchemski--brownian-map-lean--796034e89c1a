/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitBase
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Winding weights on the darts of a planar rotation system

`faceSum` sums a weight over the darts of a face. An antisymmetric integer weight with zero sum on
every face is a difference of a vertex potential. Along a vertex path there is an antisymmetric
weight supported on darts meeting the path whose face sums are a prescribed difference of two
faces.
-/

@[expose] public section

open BGW.RandomMaps

open scoped Classical

namespace BrownianMap

open scoped Classical in
/-- The sum of a weight on the darts of a face. -/
noncomputable def faceSum {m : ℕ} (R : PlanarRotationSystem m) (w : Fin (2 * m) → ℤ)
    (f : OrbitClass R.facePerm) : ℤ :=
  ∑ x with orbit R.facePerm x = f, w x

private lemma faceSum_sum {m : ℕ} (R : PlanarRotationSystem m) {ι : Type*}
    (s : Finset ι) (w : ι → Fin (2 * m) → ℤ) (f : OrbitClass R.facePerm) :
    faceSum R (fun x => ∑ i ∈ s, w i x) f = ∑ i ∈ s, faceSum R (w i) f := by
  simp only [faceSum]
  rw [Finset.sum_comm]

private lemma facePerm_apply {m : ℕ} (R : PlanarRotationSystem m) (x : Fin (2 * m)) :
    R.facePerm x = R.vertex (R.edge x) := rfl

private lemma orbit_facePerm_apply {m : ℕ} (R : PlanarRotationSystem m) (x : Fin (2 * m)) :
    orbit R.facePerm (R.facePerm x) = orbit R.facePerm x := by
  apply Quotient.sound
  exact ⟨-1, by simp⟩

private lemma orbit_facePerm_edge_eq_vertex {m : ℕ} (R : PlanarRotationSystem m)
    (x : Fin (2 * m)) :
    orbit R.facePerm (R.edge x) = orbit R.facePerm (R.vertex x) := by
  rw [← orbit_facePerm_apply R (R.edge x)]
  congr 1
  simp [facePerm_apply, R.edge_involutive]

private lemma orbit_vertex_edge_end {m : ℕ} (R : PlanarRotationSystem m) (x : Fin (2 * m)) :
    orbit R.vertex (R.facePerm x) = orbit R.vertex (R.edge x) := by
  rw [facePerm_apply]
  apply Quotient.sound
  refine ⟨-1, ?_⟩
  simp

private lemma orbit_vertex_pow {m : ℕ} (R : PlanarRotationSystem m) (x : Fin (2 * m)) (k : ℕ) :
    orbit R.vertex ((R.vertex ^ k) x) = orbit R.vertex x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (Quotient.sound (show R.vertex.SameCycle (R.vertex ((R.vertex ^ k) x))
      ((R.vertex ^ k) x) from ⟨-1, by simp⟩)).trans ih

private def dartWeight {m : ℕ} (R : PlanarRotationSystem m) (z : Fin (2 * m)) :
    Fin (2 * m) → ℤ :=
  fun x => (if x = z then 1 else 0) + (if x = R.edge z then -1 else 0)

private lemma dartWeight_antisymm {m : ℕ} (R : PlanarRotationSystem m) (z : Fin (2 * m)) :
    ∀ x, dartWeight R z (R.edge x) = - dartWeight R z x := by
  intro x
  have hzz : R.edge z ≠ z := R.edge_fixedPointFree z
  have hz' : z ≠ R.edge z := hzz.symm
  by_cases hx : x = z
  · rw [hx]
    simp [dartWeight, hzz, hz']
  · by_cases hxe : x = R.edge z
    · rw [hxe]
      simp [dartWeight, hzz, hz', R.edge_involutive z]
    · have hne1 : R.edge x ≠ z := by
        intro h
        exact hxe (by rw [← h, R.edge_involutive])
      have hne2 : R.edge x ≠ R.edge z := by
        intro h
        exact hx (R.edge.injective h)
      simp [dartWeight, hx, hxe, hne1, hne2]

private lemma dartWeight_ne_zero_iff {m : ℕ} (R : PlanarRotationSystem m) (z x : Fin (2 * m)) :
    dartWeight R z x ≠ 0 ↔ x = z ∨ x = R.edge z := by
  have hzz : R.edge z ≠ z := R.edge_fixedPointFree z
  have hz' : z ≠ R.edge z := hzz.symm
  by_cases hx1 : x = z
  · rw [hx1]
    simp [dartWeight, hz']
  · by_cases hx2 : x = R.edge z
    · rw [hx2]
      simp [dartWeight, hzz]
    · simp [dartWeight, hx1, hx2]

private lemma faceSum_dartWeight {m : ℕ} (R : PlanarRotationSystem m) (z : Fin (2 * m))
    (f : OrbitClass R.facePerm) :
    faceSum R (dartWeight R z) f =
      (if f = orbit R.facePerm z then 1 else 0) -
        (if f = orbit R.facePerm (R.edge z) then 1 else 0) := by
  simp only [faceSum, dartWeight, Finset.sum_add_distrib]
  have h1 : (∑ x with orbit R.facePerm x = f, (if x = z then (1 : ℤ) else 0)) =
      if f = orbit R.facePerm z then 1 else 0 := by simp [eq_comm]
  have h2 : (∑ x with orbit R.facePerm x = f, (if x = R.edge z then (-1 : ℤ) else 0)) =
      if f = orbit R.facePerm (R.edge z) then (-1 : ℤ) else 0 := by simp [eq_comm]
  rw [h1, h2]
  have hneg : (if f = orbit R.facePerm (R.edge z) then (-1 : ℤ) else 0) =
      -(if f = orbit R.facePerm (R.edge z) then (1 : ℤ) else 0) := by
    split_ifs <;> norm_num
  rw [hneg, sub_eq_add_neg]

private lemma exists_weight_at_vertex {m : ℕ} (R : PlanarRotationSystem m)
    (u : OrbitClass R.vertex) (f₁ f₂ : OrbitClass R.facePerm)
    (h₁ : ∃ x, orbit R.facePerm x = f₁ ∧ orbit R.vertex x = u)
    (h₂ : ∃ x, orbit R.facePerm x = f₂ ∧ orbit R.vertex x = u) :
    ∃ η : Fin (2 * m) → ℤ, (∀ x, η (R.edge x) = -η x) ∧
      (∀ x, η x ≠ 0 → u = orbit R.vertex x ∨ u = orbit R.vertex (R.edge x)) ∧
      ∀ f, faceSum R η f = (if f = f₁ then 1 else 0) - (if f = f₂ then 1 else 0) := by
  obtain ⟨a, ha_face, ha_vert⟩ := h₁
  obtain ⟨b, hb_face, hb_vert⟩ := h₂
  have hsc : R.vertex.SameCycle a b :=
    Quotient.exact (ha_vert.trans hb_vert.symm)
  obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
  let η : Fin (2 * m) → ℤ := fun x => ∑ m_1 ∈ Finset.range k, dartWeight R ((R.vertex ^ m_1) a) x
  refine ⟨η, ?_, ?_, ?_⟩
  · intro x
    simp only [η, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun m_1 _ => dartWeight_antisymm R _ x)
  · intro x hx
    have hne : ∃ m_1 ∈ Finset.range k, dartWeight R ((R.vertex ^ m_1) a) x ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨m_1, _, hm_1⟩ := hne
    have hcases := (dartWeight_ne_zero_iff R _ x).mp hm_1
    rcases hcases with hxz | hxedge
    · left
      rw [hxz]
      rw [orbit_vertex_pow]
      exact ha_vert.symm
    · right
      rw [hxedge, R.edge_involutive]
      rw [orbit_vertex_pow]
      exact ha_vert.symm
  · intro f
    simp only [η]
    rw [faceSum_sum]
    have hterm : ∀ m_1 ∈ Finset.range k,
        faceSum R (dartWeight R ((R.vertex ^ m_1) a)) f =
          (if f = orbit R.facePerm ((R.vertex ^ m_1) a) then (1 : ℤ) else 0) -
            (if f = orbit R.facePerm ((R.vertex ^ (m_1 + 1)) a) then (1 : ℤ) else 0) := by
      intro m_1 _
      rw [faceSum_dartWeight, orbit_facePerm_edge_eq_vertex]
      rw [show orbit R.facePerm (R.vertex ((R.vertex ^ m_1) a)) =
          orbit R.facePerm ((R.vertex ^ (m_1 + 1)) a) by rw [pow_succ', Equiv.Perm.mul_apply]]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_range_sub'
      (fun m_1 => if f = orbit R.facePerm ((R.vertex ^ m_1) a) then (1 : ℤ) else 0) k]
    simp [hk, ha_face, hb_face]

private lemma faceSum_add {m : ℕ} (R : PlanarRotationSystem m) (w₁ w₂ : Fin (2 * m) → ℤ)
    (f : OrbitClass R.facePerm) :
    faceSum R (fun x => w₁ x + w₂ x) f = faceSum R w₁ f + faceSum R w₂ f := by
  simp [faceSum, Finset.sum_add_distrib]

open scoped Classical in
/-- Along a path of vertices from a face `f₁` to a face `f₂` there is an antisymmetric integer
weight, carried by the darts with an end on the path, whose face sums are `1` at `f₁`, `-1` at `f₂`
and `0` elsewhere; they all vanish if `f₁ = f₂`. -/
theorem exists_weight_faceSum_eq_of_path {m : ℕ} (R : PlanarRotationSystem m)
    (p : ℕ → OrbitClass R.vertex) (l : ℕ)
    (hp : ∀ i < l, ∃ x, orbit R.vertex x = p i ∧ orbit R.vertex (R.edge x) = p (i + 1))
    (f₁ f₂ : OrbitClass R.facePerm)
    (h₁ : ∃ x, orbit R.facePerm x = f₁ ∧ orbit R.vertex x = p 0)
    (h₂ : ∃ x, orbit R.facePerm x = f₂ ∧ orbit R.vertex x = p l) :
    ∃ η : Fin (2 * m) → ℤ, (∀ x, η (R.edge x) = -η x) ∧
      (∀ x, η x ≠ 0 → ∃ i ≤ l, p i = orbit R.vertex x ∨ p i = orbit R.vertex (R.edge x)) ∧
      ∀ f, faceSum R η f = (if f = f₁ then 1 else 0) - (if f = f₂ then 1 else 0) := by
  induction l generalizing p f₁ f₂ with
  | zero =>
    obtain ⟨η, hanti, hsupp, hsum⟩ := exists_weight_at_vertex R (p 0) f₁ f₂ h₁ h₂
    refine ⟨η, hanti, ?_, hsum⟩
    intro x hx
    obtain h := hsupp x hx
    exact ⟨0, Nat.zero_le _, h⟩
  | succ l ih =>
    obtain ⟨y, hy_start, hy_end⟩ := hp l (Nat.lt_succ_self l)
    let g := orbit R.facePerm y
    have hg₁ : ∃ x, orbit R.facePerm x = g ∧ orbit R.vertex x = p l := ⟨y, rfl, hy_start⟩
    have hg₂ : ∃ x, orbit R.facePerm x = g ∧ orbit R.vertex x = p (l + 1) := by
      refine ⟨R.facePerm y, orbit_facePerm_apply R y, ?_⟩
      rw [orbit_vertex_edge_end]
      exact hy_end
    obtain ⟨η₁, hanti₁, hsupp₁, hsum₁⟩ :=
      ih (fun i => p i) (fun i hi => hp i (Nat.lt_succ_of_lt hi)) f₁ g h₁ hg₁
    obtain ⟨η₂, hanti₂, hsupp₂, hsum₂⟩ :=
      exists_weight_at_vertex R (p (l + 1)) g f₂ hg₂ h₂
    refine ⟨fun x => η₁ x + η₂ x, ?_, ?_, ?_⟩
    · intro x
      simp only [hanti₁, hanti₂]
      ring
    · intro x hx
      by_cases h₁x : η₁ x = 0
      · have h₂x : η₂ x ≠ 0 := by
          intro h₂x
          apply hx
          simp [h₁x, h₂x]
        exact ⟨l + 1, le_rfl, hsupp₂ x h₂x⟩
      · obtain ⟨i, hi, hp_i⟩ := hsupp₁ x h₁x
        exact ⟨i, Nat.le_succ_of_le hi, hp_i⟩
    · intro f
      rw [faceSum_add, hsum₁, hsum₂]
      ring

private lemma orbit_apply {D : Type*} (f : Equiv.Perm D) (x : D) :
    orbit f (f x) = orbit f x := by
  apply Quotient.sound
  exact ⟨-1, by simp⟩

private lemma pow_edge_apply {m : ℕ} (R : PlanarRotationSystem m) (k : ℕ) (x : Fin (2 * m)) :
    (R.edge ^ k) x = x ∨ (R.edge ^ k) x = R.edge x := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with h' | h'
    · rw [h']; right; rfl
    · rw [h', R.edge_involutive]; left; rfl

private lemma eq_or_edge_of_orbit_eq {m : ℕ} (R : PlanarRotationSystem m)
    {x y : Fin (2 * m)} (h : orbit R.edge x = orbit R.edge y) :
    x = y ∨ x = R.edge y := by
  have hsc : R.edge.SameCycle x y := Quotient.exact h
  obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
  have hpow := pow_edge_apply R k x
  rw [hk] at hpow
  rcases hpow with h' | h'
  · left; exact h'.symm
  · right; rw [h', R.edge_involutive]

private lemma card_orbit_edge {m : ℕ} (R : PlanarRotationSystem m) :
    Fintype.card (OrbitClass R.edge) = m := by
  have hpart : Fintype.card (Fin (2 * m)) =
      ∑ c : OrbitClass R.edge,
        (Finset.univ.filter fun x => orbit R.edge x = c).card := by
    rw [Fintype.card]
    rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := orbit R.edge) (fun x _ => Finset.mem_univ _)]
  have hfiber : ∀ c : OrbitClass R.edge,
      (Finset.univ.filter fun x => orbit R.edge x = c).card = 2 := by
    intro c
    obtain ⟨y, hy⟩ := Quotient.exists_rep c
    have hfilter : (Finset.univ.filter fun x => orbit R.edge x = c) = {y, R.edge y} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        rcases eq_or_edge_of_orbit_eq R (hx.trans hy.symm) with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact hy
        · rw [orbit_apply]; exact hy
    rw [hfilter]
    exact Finset.card_pair (R.edge_fixedPointFree y).symm
  have hsum : (∑ c : OrbitClass R.edge,
      (Finset.univ.filter fun x => orbit R.edge x = c).card) =
      Fintype.card (OrbitClass R.edge) * 2 := by
    rw [Finset.sum_congr rfl (fun c _ => hfiber c)]
    simp [Finset.sum_const]
  rw [hsum] at hpart
  rw [Fintype.card_fin] at hpart
  omega

private noncomputable def antisymmSubmodule {m : ℕ} (R : PlanarRotationSystem m) :
    Submodule ℚ (Fin (2 * m) → ℚ) where
  carrier := {ω | ∀ x, ω (R.edge x) = -ω x}
  add_mem' := by
    intro a b ha hb x
    simp only [Pi.add_apply]
    rw [ha x, hb x]
    ring
  zero_mem' := by
    intro x
    simp
  smul_mem' := by
    intro c a ha x
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ha x]
    ring

private noncomputable def edgeRep {m : ℕ} (R : PlanarRotationSystem m)
    (c : OrbitClass R.edge) : Fin (2 * m) :=
  Classical.choose (Quotient.exists_rep c)

private lemma orbit_edgeRep {m : ℕ} (R : PlanarRotationSystem m) (c : OrbitClass R.edge) :
    orbit R.edge (edgeRep R c) = c :=
  Classical.choose_spec (Quotient.exists_rep c)

private lemma eq_edgeRep_or_eq_edge_edgeRep {m : ℕ} (R : PlanarRotationSystem m)
    (x : Fin (2 * m)) :
    x = edgeRep R (orbit R.edge x) ∨ x = R.edge (edgeRep R (orbit R.edge x)) := by
  have h : orbit R.edge x = orbit R.edge (edgeRep R (orbit R.edge x)) := by
    rw [orbit_edgeRep]
  exact eq_or_edge_of_orbit_eq R h

private noncomputable def antisymmToEdge {m : ℕ} (R : PlanarRotationSystem m) :
    antisymmSubmodule R →ₗ[ℚ] (OrbitClass R.edge → ℚ) where
  toFun ω c := ω.1 (edgeRep R c)
  map_add' ω₁ ω₂ := by ext c; rfl
  map_smul' a ω := by ext c; rfl

private noncomputable def edgeWeight {m : ℕ} (R : PlanarRotationSystem m)
    (g : OrbitClass R.edge → ℚ) : Fin (2 * m) → ℚ :=
  fun x => if x = edgeRep R (orbit R.edge x) then g (orbit R.edge x) else -g (orbit R.edge x)

private lemma edgeWeight_edgeRep {m : ℕ} (R : PlanarRotationSystem m)
    (g : OrbitClass R.edge → ℚ) (c : OrbitClass R.edge) :
    edgeWeight R g (edgeRep R c) = g c := by
  unfold edgeWeight
  rw [orbit_edgeRep]
  simp

private lemma edgeWeight_edge_edgeRep {m : ℕ} (R : PlanarRotationSystem m)
    (g : OrbitClass R.edge → ℚ) (c : OrbitClass R.edge) :
    edgeWeight R g (R.edge (edgeRep R c)) = -g c := by
  unfold edgeWeight
  have hc : orbit R.edge (R.edge (edgeRep R c)) = c := by
    rw [orbit_apply, orbit_edgeRep]
  have hne : R.edge (edgeRep R c) ≠ edgeRep R c := R.edge_fixedPointFree (edgeRep R c)
  rw [hc]
  simp [hne]

private lemma edgeWeight_antisymm {m : ℕ} (R : PlanarRotationSystem m)
    (g : OrbitClass R.edge → ℚ) : ∀ x, edgeWeight R g (R.edge x) = - edgeWeight R g x := by
  intro x
  rcases eq_edgeRep_or_eq_edge_edgeRep R x with hx | hx
  · rw [hx]
    rw [edgeWeight_edge_edgeRep, edgeWeight_edgeRep]
  · rw [hx]
    rw [R.edge_involutive, edgeWeight_edgeRep, edgeWeight_edge_edgeRep]
    ring

private noncomputable def edgeToAntisymm {m : ℕ} (R : PlanarRotationSystem m) :
    (OrbitClass R.edge → ℚ) →ₗ[ℚ] antisymmSubmodule R where
  toFun g := ⟨edgeWeight R g, edgeWeight_antisymm R g⟩
  map_add' g₁ g₂ := by
    ext x
    change edgeWeight R (g₁ + g₂) x = edgeWeight R g₁ x + edgeWeight R g₂ x
    unfold edgeWeight
    by_cases hx : x = edgeRep R (orbit R.edge x)
    · simp only [ite_eq_left hx, Pi.add_apply]
    · simp only [ite_eq_right hx, Pi.add_apply, neg_add]
  map_smul' a g := by
    ext x
    change edgeWeight R (a • g) x = a • edgeWeight R g x
    unfold edgeWeight
    by_cases hx : x = edgeRep R (orbit R.edge x)
    · simp only [ite_eq_left hx, Pi.smul_apply, smul_eq_mul]
    · simp only [ite_eq_right hx, Pi.smul_apply, smul_eq_mul, mul_neg]

private lemma antisymmToEdge_edgeToAntisymm {m : ℕ} (R : PlanarRotationSystem m)
    (g : OrbitClass R.edge → ℚ) :
    antisymmToEdge R (edgeToAntisymm R g) = g := by
  ext c
  exact edgeWeight_edgeRep R g c

private lemma edgeToAntisymm_antisymmToEdge {m : ℕ} (R : PlanarRotationSystem m)
    (ω : antisymmSubmodule R) :
    edgeToAntisymm R (antisymmToEdge R ω) = ω := by
  ext x
  change edgeWeight R (antisymmToEdge R ω) x = ω.1 x
  rcases eq_edgeRep_or_eq_edge_edgeRep R x with hx | hx
  · rw [hx, edgeWeight_edgeRep]
    rfl
  · rw [hx, edgeWeight_edge_edgeRep]
    exact (ω.2 (edgeRep R (orbit R.edge x))).symm

private noncomputable def antisymmEquiv {m : ℕ} (R : PlanarRotationSystem m) :
    antisymmSubmodule R ≃ₗ[ℚ] (OrbitClass R.edge → ℚ) where
  toFun := antisymmToEdge R
  invFun := edgeToAntisymm R
  map_add' := (antisymmToEdge R).map_add
  map_smul' := (antisymmToEdge R).map_smul
  left_inv := edgeToAntisymm_antisymmToEdge R
  right_inv := antisymmToEdge_edgeToAntisymm R

private lemma finrank_antisymmSubmodule {m : ℕ} (R : PlanarRotationSystem m) :
    Module.finrank ℚ (antisymmSubmodule R) = m := by
  have h := (antisymmEquiv R).finrank_eq
  rw [Module.finrank_pi] at h
  rw [h, card_orbit_edge R]

private lemma exists_dart_of_planar {m : ℕ} (R : PlanarRotationSystem m) :
    Nonempty (Fin (2 * m)) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hv : IsEmpty (OrbitClass R.vertex) :=
    ⟨fun q => Quotient.inductionOn q fun d => h.elim d⟩
  have hf : IsEmpty (OrbitClass R.facePerm) :=
    ⟨fun q => Quotient.inductionOn q fun d => h.elim d⟩
  have hg := R.genus_zero
  change Nat.card (OrbitClass R.vertex) + Nat.card (OrbitClass R.facePerm) = m + 2 at hg
  rw [@Nat.card_of_isEmpty _ hv, @Nat.card_of_isEmpty _ hf] at hg
  omega

private lemma m_pos_of_planar {m : ℕ} (R : PlanarRotationSystem m) : 0 < m := by
  obtain ⟨d⟩ := exists_dart_of_planar R
  have := d.isLt
  omega

private lemma nonempty_vertex_of_planar {m : ℕ} (R : PlanarRotationSystem m) :
    Nonempty (OrbitClass R.vertex) := by
  obtain ⟨d⟩ := exists_dart_of_planar R
  exact ⟨orbit R.vertex d⟩

private lemma nonempty_face_of_planar {m : ℕ} (R : PlanarRotationSystem m) :
    Nonempty (OrbitClass R.facePerm) := by
  obtain ⟨d⟩ := exists_dart_of_planar R
  exact ⟨orbit R.facePerm d⟩

private lemma card_vertex_add_card_face {m : ℕ} (R : PlanarRotationSystem m) :
    Fintype.card (OrbitClass R.vertex) + Fintype.card (OrbitClass R.facePerm) = m + 2 := by
  have h := R.genus_zero
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h

private noncomputable def coboundary {m : ℕ} (R : PlanarRotationSystem m) :
    (OrbitClass R.vertex → ℚ) →ₗ[ℚ] antisymmSubmodule R where
  toFun F :=
    ⟨fun x => F (orbit R.vertex (R.edge x)) - F (orbit R.vertex x), by
      intro x
      change F (orbit R.vertex (R.edge (R.edge x))) - F (orbit R.vertex (R.edge x)) =
        -(F (orbit R.vertex (R.edge x)) - F (orbit R.vertex x))
      rw [R.edge_involutive]
      ring
    ⟩
  map_add' F G := by
    ext x
    change (F + G) (orbit R.vertex (R.edge x)) - (F + G) (orbit R.vertex x) =
      (F (orbit R.vertex (R.edge x)) - F (orbit R.vertex x)) +
        (G (orbit R.vertex (R.edge x)) - G (orbit R.vertex x))
    simp only [Pi.add_apply]
    ring
  map_smul' a F := by
    ext x
    change (a • F) (orbit R.vertex (R.edge x)) - (a • F) (orbit R.vertex x) =
      a * (F (orbit R.vertex (R.edge x)) - F (orbit R.vertex x))
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private noncomputable def faceSumLinear {m : ℕ} (R : PlanarRotationSystem m) :
    antisymmSubmodule R →ₗ[ℚ] (OrbitClass R.facePerm → ℚ) where
  toFun ω f := ∑ x with orbit R.facePerm x = f, ω.1 x
  map_add' ω₁ ω₂ := by
    ext f
    change (∑ x with orbit R.facePerm x = f, (ω₁.1 x + ω₂.1 x)) =
      (∑ x with orbit R.facePerm x = f, ω₁.1 x) +
        (∑ x with orbit R.facePerm x = f, ω₂.1 x)
    rw [Finset.sum_add_distrib]
  map_smul' a ω := by
    ext f
    change (∑ x with orbit R.facePerm x = f, (a * ω.1 x)) =
      a * (∑ x with orbit R.facePerm x = f, ω.1 x)
    rw [Finset.mul_sum]

private lemma faceSumLinear_apply {m : ℕ} (R : PlanarRotationSystem m)
    (ω : antisymmSubmodule R) (f : OrbitClass R.facePerm) :
    faceSumLinear R ω f = ∑ x with orbit R.facePerm x = f, ω.1 x := rfl

private noncomputable def totalFaceWeight {m : ℕ} (R : PlanarRotationSystem m) :
    (OrbitClass R.facePerm → ℚ) →ₗ[ℚ] ℚ where
  toFun c := ∑ f, c f
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib]
  map_smul' a c := by
    change (∑ f, a * c f) = a * ∑ f, c f
    rw [Finset.mul_sum]

private lemma sum_sub_facePerm_eq_zero {m : ℕ} (R : PlanarRotationSystem m)
    (h : Fin (2 * m) → ℚ) (g : OrbitClass R.facePerm) :
    (∑ x with orbit R.facePerm x = g, (h (R.facePerm x) - h x)) = 0 := by
  let A : Finset (Fin (2 * m)) := Finset.univ.filter (fun x => orbit R.facePerm x = g)
  have hset : (∑ x with orbit R.facePerm x = g, (h (R.facePerm x) - h x)) =
      ∑ x ∈ A, (h (R.facePerm x) - h x) := rfl
  rw [hset, Finset.sum_sub_distrib]
  have hst : ∀ x, x ∈ A ↔ R.facePerm x ∈ A := by
    intro x
    simp [A, orbit_facePerm_apply]
  have hsum : (∑ x ∈ A, h (R.facePerm x)) = ∑ x ∈ A, h x := by
    simpa using (Finset.sum_equiv R.facePerm (s := A) (t := A) hst
      (f := fun x => h (R.facePerm x)) (g := h) (fun x _ => rfl))
  rw [hsum, sub_self]

private lemma coboundary_mem_ker_faceSumLinear {m : ℕ} (R : PlanarRotationSystem m)
    (F : OrbitClass R.vertex → ℚ) :
    coboundary R F ∈ LinearMap.ker (faceSumLinear R) := by
  rw [LinearMap.mem_ker]
  ext g
  have hterm : ∀ x : Fin (2 * m),
      F (orbit R.vertex (R.edge x)) = F (orbit R.vertex (R.facePerm x)) := by
    intro x
    rw [orbit_vertex_edge_end]
  change (∑ x with orbit R.facePerm x = g,
    (F (orbit R.vertex (R.edge x)) - F (orbit R.vertex x))) = 0
  simp_rw [hterm]
  exact sum_sub_facePerm_eq_zero R (fun x => F (orbit R.vertex x)) g

private lemma sum_antisymm_eq_zero {m : ℕ} (R : PlanarRotationSystem m)
    (ω : antisymmSubmodule R) :
    (∑ x : Fin (2 * m), ω.1 x) = 0 := by
  have h1 : (∑ x, ω.1 (R.edge x)) = ∑ x, ω.1 x := Equiv.sum_comp R.edge ω.1
  have h2 : (∑ x, ω.1 (R.edge x)) = -∑ x, ω.1 x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => ω.2 x)
  have h3 : (∑ x, ω.1 x) = -∑ x, ω.1 x := h1.symm.trans h2
  linarith

private lemma faceSumLinear_mem_ker_totalFaceWeight {m : ℕ} (R : PlanarRotationSystem m)
    (ω : antisymmSubmodule R) :
    faceSumLinear R ω ∈ LinearMap.ker (totalFaceWeight R) := by
  rw [LinearMap.mem_ker]
  change (∑ f, faceSumLinear R ω f) = 0
  have hsum : (∑ f, faceSumLinear R ω f) = ∑ x : Fin (2 * m), ω.1 x := by
    simp only [faceSumLinear_apply]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := orbit R.facePerm) (f := ω.1) (fun x _ => Finset.mem_univ _)]
  rw [hsum, sum_antisymm_eq_zero R ω]

private lemma ker_coboundary_eq_span_const {m : ℕ} (R : PlanarRotationSystem m) :
    LinearMap.ker (coboundary R) = ℚ ∙ (fun _ : OrbitClass R.vertex => (1 : ℚ)) := by
  apply le_antisymm
  · intro F hF
    have hzero : (coboundary R F).1 = 0 := by
      have h := LinearMap.mem_ker.mp hF
      exact congrArg Subtype.val h
    have hstep : ∀ x : Fin (2 * m), F (orbit R.vertex (R.edge x)) = F (orbit R.vertex x) := by
      intro x
      have h := congrFun hzero x
      change F (orbit R.vertex (R.edge x)) - F (orbit R.vertex x) = 0 at h
      exact sub_eq_zero.mp h
    have hword : ∀ gs : List (Equiv.Perm (Fin (2 * m))),
        (∀ g ∈ gs, g = R.edge ∨ g = R.edge.symm ∨ g = R.vertex ∨ g = R.vertex.symm) →
        ∀ d, F (orbit R.vertex d) =
          F (orbit R.vertex (gs.foldl (fun x g => g x) d)) := by
      intro gs
      induction gs with
      | nil => intro _ d; rfl
      | cons g gs ih =>
        intro hgs d
        have hg := hgs g List.mem_cons_self
        have hstep_g : F (orbit R.vertex d) = F (orbit R.vertex (g d)) := by
          rcases hg with rfl | rfl | rfl | rfl
          · exact (hstep d).symm
          · have hsymm : R.edge.symm d = R.edge d := by
              apply R.edge.injective
              simp [R.edge_involutive]
            rw [hsymm]
            exact (hstep d).symm
          · rw [orbit_apply]
          · have hsymm : orbit R.vertex (R.vertex.symm d) = orbit R.vertex d := by
              simpa using (orbit_apply R.vertex (R.vertex.symm d)).symm
            rw [hsymm]
        have ih' := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) (g d)
        rw [List.foldl_cons]
        exact hstep_g.trans ih'
    have hconst : ∀ v w : OrbitClass R.vertex, F v = F w := by
      intro v w
      induction v using Quotient.inductionOn with
      | _ d =>
        induction w using Quotient.inductionOn with
        | _ e =>
          obtain ⟨gs, hgs, hfold⟩ := R.connected d e
          have h := hword gs hgs d
          rw [hfold] at h
          exact h
    obtain ⟨v₀⟩ := nonempty_vertex_of_planar R
    have hEq : F = F v₀ • (fun _ : OrbitClass R.vertex => (1 : ℚ)) := by
      ext v
      simp [hconst v v₀]
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro F hF
    rw [Set.mem_singleton_iff] at hF
    subst hF
    show coboundary R (fun _ : OrbitClass R.vertex => (1 : ℚ)) = 0
    ext x
    change (1 : ℚ) - 1 = 0
    ring

private lemma finrank_ker_coboundary {m : ℕ} (R : PlanarRotationSystem m) :
    Module.finrank ℚ (LinearMap.ker (coboundary R)) = 1 := by
  rw [ker_coboundary_eq_span_const]
  apply finrank_span_singleton
  intro h
  obtain ⟨v⟩ := nonempty_vertex_of_planar R
  have h1 : (1 : ℚ) = 0 := by simpa using congrFun h v
  exact (by norm_num : (1 : ℚ) ≠ 0) h1

private lemma finrank_range_coboundary_eq {m : ℕ} (R : PlanarRotationSystem m) :
    Module.finrank ℚ (LinearMap.range (coboundary R)) =
      Fintype.card (OrbitClass R.vertex) - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (coboundary R)
  rw [finrank_ker_coboundary, Module.finrank_pi] at h
  omega

private noncomputable def dartDelta {m : ℕ} (R : PlanarRotationSystem m) (z : Fin (2 * m)) :
    antisymmSubmodule R :=
  ⟨fun x => (dartWeight R z x : ℚ), by
    intro x
    change (dartWeight R z (R.edge x) : ℚ) = -(dartWeight R z x : ℚ)
    rw [dartWeight_antisymm R z x]
    simp
  ⟩

private lemma faceSumLinear_dartDelta {m : ℕ} (R : PlanarRotationSystem m)
    (z : Fin (2 * m)) (f : OrbitClass R.facePerm) :
    faceSumLinear R (dartDelta R z) f =
      (if f = orbit R.facePerm z then (1 : ℚ) else 0) -
        (if f = orbit R.facePerm (R.edge z) then (1 : ℚ) else 0) := by
  have hcast : faceSumLinear R (dartDelta R z) f =
      ((faceSum R (dartWeight R z) f : ℤ) : ℚ) := by
    simp only [faceSumLinear_apply, faceSum, dartDelta]
    push_cast
    rfl
  rw [hcast, faceSum_dartWeight]
  push_cast
  rfl

private lemma faceSumLinear_dartDelta_eq_single {m : ℕ} (R : PlanarRotationSystem m)
    (z : Fin (2 * m)) :
    faceSumLinear R (dartDelta R z) =
      Pi.single (orbit R.facePerm z) (1 : ℚ) -
        Pi.single (orbit R.facePerm (R.edge z)) (1 : ℚ) := by
  ext f
  rw [faceSumLinear_dartDelta]
  simp [Pi.single_apply]

private lemma single_sub_mem_range_faceSumLinear {m : ℕ} (R : PlanarRotationSystem m)
    (f g : OrbitClass R.facePerm) :
    Pi.single f (1 : ℚ) - Pi.single g (1 : ℚ) ∈ LinearMap.range (faceSumLinear R) := by
  let Z := LinearMap.range (faceSumLinear R)
  have hdart : ∀ z : Fin (2 * m),
      Pi.single (orbit R.facePerm z) (1 : ℚ) -
        Pi.single (orbit R.facePerm (R.edge z)) (1 : ℚ) ∈ Z := by
    intro z
    rw [← faceSumLinear_dartDelta_eq_single R z]
    exact ⟨dartDelta R z, rfl⟩
  have hrefl : ∀ f : OrbitClass R.facePerm,
      Pi.single f (1 : ℚ) - Pi.single f (1 : ℚ) ∈ Z := by
    intro f
    simp [Z]
  have hsymm : ∀ {f g : OrbitClass R.facePerm},
      Pi.single f (1 : ℚ) - Pi.single g (1 : ℚ) ∈ Z →
      Pi.single g (1 : ℚ) - Pi.single f (1 : ℚ) ∈ Z := by
    intro f g h
    have hneg : -(Pi.single f (1 : ℚ) - Pi.single g (1 : ℚ)) ∈ Z := Z.neg_mem h
    convert hneg using 1
    ext x
    simp [Pi.single_apply]
  have htrans : ∀ {f g h : OrbitClass R.facePerm},
      Pi.single f (1 : ℚ) - Pi.single g (1 : ℚ) ∈ Z →
      Pi.single g (1 : ℚ) - Pi.single h (1 : ℚ) ∈ Z →
      Pi.single f (1 : ℚ) - Pi.single h (1 : ℚ) ∈ Z := by
    intro f g h h₁ h₂
    have hadd := Z.add_mem h₁ h₂
    convert hadd using 1
    ext x
    simp [Pi.single_apply]
  have hword : ∀ gs : List (Equiv.Perm (Fin (2 * m))),
      (∀ g ∈ gs, g = R.edge ∨ g = R.edge.symm ∨ g = R.vertex ∨ g = R.vertex.symm) →
      ∀ d : Fin (2 * m),
        Pi.single (orbit R.facePerm d) (1 : ℚ) -
          Pi.single (orbit R.facePerm (gs.foldl (fun x g => g x) d)) (1 : ℚ) ∈ Z := by
    intro gs
    induction gs with
    | nil =>
      intro _ d
      simp
    | cons g gs ih =>
      intro hgs d
      have hg := hgs g List.mem_cons_self
      have hstep : Pi.single (orbit R.facePerm d) (1 : ℚ) -
          Pi.single (orbit R.facePerm (g d)) (1 : ℚ) ∈ Z := by
        rcases hg with rfl | rfl | rfl | rfl
        · exact hdart d
        · have hsymm_edge : R.edge.symm d = R.edge d := by
            apply R.edge.injective
            simp [R.edge_involutive]
          rw [hsymm_edge]
          exact hdart d
        · have hface : orbit R.facePerm (R.vertex d) = orbit R.facePerm (R.edge d) :=
            (orbit_facePerm_edge_eq_vertex R d).symm
          rw [hface]
          exact hdart d
        · let z := R.vertex.symm d
          have hz : R.vertex z = d := by simp [z]
          have hdart_z := hdart z
          have hedge : orbit R.facePerm (R.edge z) = orbit R.facePerm d := by
            rw [orbit_facePerm_edge_eq_vertex R z, hz]
          rw [hedge] at hdart_z
          exact hsymm hdart_z
      have ih' := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) (g d)
      rw [List.foldl_cons]
      exact htrans hstep ih'
  induction f using Quotient.inductionOn with
  | _ d =>
    induction g using Quotient.inductionOn with
    | _ e =>
      obtain ⟨gs, hgs, hfold⟩ := R.connected d e
      have h := hword gs hgs d
      rw [hfold] at h
      exact h

private lemma single_sub_single_smul {ι : Type*} [DecidableEq ι] (f g : ι) (a : ℚ) :
    (Pi.single f a - Pi.single g a : ι → ℚ) =
      a • (Pi.single f (1 : ℚ) - Pi.single g (1 : ℚ)) := by
  by_cases hfg : f = g
  · subst hfg
    simp
  · ext x
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases h1 : x = f
    · have h2 : x ≠ g := fun h => hfg (h1.symm.trans h)
      simp [h1, hfg]
    · by_cases h2 : x = g
      · simp [h2, Ne.symm hfg]
      · simp [h1, h2]

private lemma ker_totalFaceWeight_le_range_faceSumLinear {m : ℕ} (R : PlanarRotationSystem m) :
    LinearMap.ker (totalFaceWeight R) ≤ LinearMap.range (faceSumLinear R) := by
  intro c hc
  have hsum : (∑ f, c f) = 0 := by
    have h := LinearMap.mem_ker.mp hc
    change (∑ f, c f) = 0 at h
    exact h
  obtain ⟨f₀⟩ := nonempty_face_of_planar R
  let Z := LinearMap.range (faceSumLinear R)
  have hterm : ∀ f : OrbitClass R.facePerm,
      Pi.single f (c f) - Pi.single f₀ (c f) ∈ Z := by
    intro f
    by_cases hf : f = f₀
    · subst hf
      simp [Z]
    · have hdiff := single_sub_mem_range_faceSumLinear R f f₀
      have hmul : c f • (Pi.single f (1 : ℚ) - Pi.single f₀ (1 : ℚ)) ∈ Z :=
        Z.smul_mem (c f) hdiff
      rw [single_sub_single_smul f f₀ (c f)]
      exact hmul
  have hc_eq : c = ∑ f : OrbitClass R.facePerm,
      (Pi.single f (c f) - Pi.single f₀ (c f)) := by
    ext g
    have h1 : (∑ f : OrbitClass R.facePerm,
        (Pi.single f (c f) : OrbitClass R.facePerm → ℚ) g) = c g := by
      simp [Pi.single_apply]
    have h2 : (∑ f : OrbitClass R.facePerm,
        (Pi.single f₀ (c f) : OrbitClass R.facePerm → ℚ) g) = 0 := by
      by_cases hg : g = f₀
      · subst hg
        simp [hsum]
      · simp [hg]
    calc
      c g = (∑ f : OrbitClass R.facePerm,
          (Pi.single f (c f) : OrbitClass R.facePerm → ℚ) g) := h1.symm
      _ = (∑ f : OrbitClass R.facePerm,
          (Pi.single f (c f) : OrbitClass R.facePerm → ℚ) g) -
            ∑ f : OrbitClass R.facePerm,
              (Pi.single f₀ (c f) : OrbitClass R.facePerm → ℚ) g := by rw [h2, sub_zero]
      _ = ∑ f : OrbitClass R.facePerm,
            ((Pi.single f (c f) : OrbitClass R.facePerm → ℚ) g -
              (Pi.single f₀ (c f) : OrbitClass R.facePerm → ℚ) g) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ f : OrbitClass R.facePerm,
            (Pi.single f (c f) - Pi.single f₀ (c f) : OrbitClass R.facePerm → ℚ) g := by
            simp only [Pi.sub_apply]
      _ = (∑ f : OrbitClass R.facePerm,
            (Pi.single f (c f) - Pi.single f₀ (c f) : OrbitClass R.facePerm → ℚ)) g := by
            exact (Fintype.sum_apply g
              (fun f => (Pi.single f (c f) - Pi.single f₀ (c f) : OrbitClass R.facePerm → ℚ))).symm
  rw [hc_eq]
  exact Z.sum_mem (fun f _ => hterm f)

private lemma range_faceSumLinear_eq_ker_totalFaceWeight {m : ℕ} (R : PlanarRotationSystem m) :
    LinearMap.range (faceSumLinear R) = LinearMap.ker (totalFaceWeight R) := by
  apply le_antisymm
  · intro c hc
    obtain ⟨ω, rfl⟩ := hc
    exact faceSumLinear_mem_ker_totalFaceWeight R ω
  · exact ker_totalFaceWeight_le_range_faceSumLinear R

private lemma finrank_range_faceSumLinear_eq {m : ℕ} (R : PlanarRotationSystem m) :
    Module.finrank ℚ (LinearMap.range (faceSumLinear R)) =
      Fintype.card (OrbitClass R.facePerm) - 1 := by
  have hsurj : LinearMap.range (totalFaceWeight R) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro a
    obtain ⟨f₀⟩ := nonempty_face_of_planar R
    refine ⟨Pi.single f₀ a, ?_⟩
    change (∑ f, Pi.single f₀ a f) = a
    simp [Pi.single_apply]
  have hrank := LinearMap.finrank_range_add_finrank_ker (totalFaceWeight R)
  rw [hsurj, finrank_top ℚ ℚ, Module.finrank_self ℚ, Module.finrank_pi] at hrank
  rw [range_faceSumLinear_eq_ker_totalFaceWeight]
  omega

private lemma ker_faceSumLinear_eq_range_coboundary {m : ℕ} (R : PlanarRotationSystem m) :
    LinearMap.ker (faceSumLinear R) = LinearMap.range (coboundary R) := by
  have hle : LinearMap.range (coboundary R) ≤ LinearMap.ker (faceSumLinear R) := by
    intro ω hω
    obtain ⟨F, rfl⟩ := hω
    exact coboundary_mem_ker_faceSumLinear R F
  have hrankS := LinearMap.finrank_range_add_finrank_ker (faceSumLinear R)
  rw [finrank_antisymmSubmodule] at hrankS
  have hS_eq := finrank_range_faceSumLinear_eq R
  have hD_eq := finrank_range_coboundary_eq R
  have hcard := card_vertex_add_card_face R
  have hVpos : 0 < Fintype.card (OrbitClass R.vertex) :=
    Fintype.card_pos_iff.mpr (nonempty_vertex_of_planar R)
  have hFpos : 0 < Fintype.card (OrbitClass R.facePerm) :=
    Fintype.card_pos_iff.mpr (nonempty_face_of_planar R)
  have hD_plus : Module.finrank ℚ (LinearMap.range (coboundary R)) + 1 =
      Fintype.card (OrbitClass R.vertex) := by omega
  have hS_plus : Module.finrank ℚ (LinearMap.range (faceSumLinear R)) + 1 =
      Fintype.card (OrbitClass R.facePerm) := by omega
  have hEqRank : Module.finrank ℚ (LinearMap.ker (faceSumLinear R)) =
      Module.finrank ℚ (LinearMap.range (coboundary R)) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hEqRank.symm).symm

/-- An antisymmetric weight with zero sum on every face is the difference of a function on vertices.
-/
theorem exists_potential_of_faceSum_eq_zero {m : ℕ} (R : PlanarRotationSystem m)
    (w : Fin (2 * m) → ℤ) (hanti : ∀ x, w (R.edge x) = -w x)
    (hface : ∀ f, faceSum R w f = 0) :
    ∃ F : OrbitClass R.vertex → ℤ, ∀ x,
      w x = F (orbit R.vertex (R.edge x)) - F (orbit R.vertex x) := by
  let ω : antisymmSubmodule R :=
    ⟨fun x => (w x : ℚ), by
      intro x
      change (w (R.edge x) : ℚ) = -(w x : ℚ)
      rw [hanti x]
      simp
    ⟩
  have hωker : ω ∈ LinearMap.ker (faceSumLinear R) := by
    rw [LinearMap.mem_ker]
    ext f
    have hcast : faceSumLinear R ω f = ((faceSum R w f : ℤ) : ℚ) := by
      simp only [faceSumLinear_apply, faceSum, ω]
      push_cast
      rfl
    rw [hcast, hface f]
    simp
  have hωrange : ω ∈ LinearMap.range (coboundary R) := by
    rw [← ker_faceSumLinear_eq_range_coboundary R]
    exact hωker
  obtain ⟨F₀, hF₀⟩ := hωrange
  obtain ⟨d₀⟩ := exists_dart_of_planar R
  let v₀ : OrbitClass R.vertex := orbit R.vertex d₀
  let F : OrbitClass R.vertex → ℚ := fun v => F₀ v - F₀ v₀
  have hdiff : ∀ x : Fin (2 * m),
      F (orbit R.vertex (R.edge x)) - F (orbit R.vertex x) = (w x : ℚ) := by
    intro x
    have h := congrArg (fun z : antisymmSubmodule R => z.1 x) hF₀
    change F₀ (orbit R.vertex (R.edge x)) - F₀ (orbit R.vertex x) = (w x : ℚ) at h
    change (F₀ (orbit R.vertex (R.edge x)) - F₀ v₀) -
      (F₀ (orbit R.vertex x) - F₀ v₀) = (w x : ℚ)
    linarith
  let IntVal : OrbitClass R.vertex → Prop := fun v => ∃ z : ℤ, F v = (z : ℚ)
  have hstep_word : ∀ gs : List (Equiv.Perm (Fin (2 * m))),
      (∀ g ∈ gs, g = R.edge ∨ g = R.edge.symm ∨ g = R.vertex ∨ g = R.vertex.symm) →
      ∀ y : Fin (2 * m), IntVal (orbit R.vertex y) →
        IntVal (orbit R.vertex (gs.foldl (fun x g => g x) y)) := by
    intro gs
    induction gs with
    | nil => intro _ y hy; exact hy
    | cons g gs ih =>
      intro hgs y hy
      have hg := hgs g List.mem_cons_self
      have hstep : IntVal (orbit R.vertex (g y)) := by
        rcases hg with rfl | rfl | rfl | rfl
        · obtain ⟨z, hz⟩ := hy
          refine ⟨z + w y, ?_⟩
          have h := hdiff y
          rw [hz] at h
          push_cast
          linarith
        · have hsymm_edge : R.edge.symm y = R.edge y := by
            apply R.edge.injective
            simp [R.edge_involutive]
          rw [hsymm_edge]
          obtain ⟨z, hz⟩ := hy
          refine ⟨z + w y, ?_⟩
          have h := hdiff y
          rw [hz] at h
          push_cast
          linarith
        · simpa [orbit_apply] using hy
        · have hsymm : orbit R.vertex (R.vertex.symm y) = orbit R.vertex y := by
            simpa using (orbit_apply R.vertex (R.vertex.symm y)).symm
          rw [hsymm]
          exact hy
      have ih' := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) (g y) hstep
      rw [List.foldl_cons]
      exact ih'
  have hint : ∀ v : OrbitClass R.vertex, IntVal v := by
    intro v
    induction v using Quotient.inductionOn with
    | _ e =>
      obtain ⟨gs, hgs, hfold⟩ := R.connected d₀ e
      have hbase : IntVal (orbit R.vertex d₀) := by
        refine ⟨0, ?_⟩
        change F₀ (orbit R.vertex d₀) - F₀ (orbit R.vertex d₀) = ((0 : ℤ) : ℚ)
        simp
      have h := hstep_word gs hgs d₀ hbase
      rw [hfold] at h
      exact h
  choose FZ hFZ using hint
  refine ⟨FZ, ?_⟩
  intro x
  have h := hdiff x
  rw [hFZ (orbit R.vertex (R.edge x)), hFZ (orbit R.vertex x)] at h
  have hcast : ((FZ (orbit R.vertex (R.edge x)) -
      FZ (orbit R.vertex x) : ℤ) : ℚ) = (w x : ℚ) := by
    push_cast
    exact h
  exact (Int.cast_injective hcast).symm

end BrownianMap

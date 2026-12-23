/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.TreeArc
public import BrownianMap.Probability.BrownianPath
public import BrownianMap.Snake.LabelRegularity
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Labels along the arcs of the tree

For a continuous coding function `e` and a centred Gaussian process `z` on the unit interval
with covariance `min_{[s,t]} e`, we study the labels `z` on the arcs of the coded tree. Almost
surely, the labels are monotone on no arc and attain the minimum over an arc at no two interior
points. For a fixed time, and simultaneously at all branch points, they go below their first
value immediately on every arc that starts there. The proofs go through two predicates on the arcs
between times in a dense set, `DenseArcProps` and `BranchArcProps`, and deterministic lemmas that
extend them to all arcs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval NNReal ENNReal
open BGW.ContinuumTrees.Coding

namespace BrownianMap

private lemma nonneg_of_covariance {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) :
    ∀ t, 0 ≤ e t := by
  intro t
  rw [← intervalMin_self e t, ← hc t t]
  have hsq : (fun z : C(I, ℝ) => z t * z t) = fun z => (z t) ^ 2 := by
    ext z
    ring
  rw [hsq]
  exact integral_nonneg fun z => sq_nonneg (z t)

private lemma integral_sq_eval_sub {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) (s t : I) :
    ∫ z, (z s - z t) ^ 2 ∂ν = codingDist e s t := by
  have hgs : ∀ u : I, HasGaussianLaw (fun z : C(I, ℝ) => z u) ν :=
    fun u => hg.hasGaussianLaw_eval u
  have hss : Integrable (fun z : C(I, ℝ) => z s * z s) ν :=
    (hgs s).memLp_two.integrable_mul (hgs s).memLp_two
  have hst : Integrable (fun z : C(I, ℝ) => z s * z t) ν :=
    (hgs s).memLp_two.integrable_mul (hgs t).memLp_two
  have htt : Integrable (fun z : C(I, ℝ) => z t * z t) ν :=
    (hgs t).memLp_two.integrable_mul (hgs t).memLp_two
  have hmul2 : Integrable (fun z : C(I, ℝ) => (2 : ℝ) * (z s * z t)) ν := hst.const_mul 2
  have hsubi : Integrable (fun z : C(I, ℝ) => z s * z s - 2 * (z s * z t)) ν := hss.sub hmul2
  calc ∫ z, (z s - z t) ^ 2 ∂ν
      = ∫ z, (z s * z s - 2 * (z s * z t) + z t * z t) ∂ν := by
          congr 1
          ext z
          ring
    _ = ∫ z, (z s * z s - 2 * (z s * z t)) ∂ν + ∫ z, z t * z t ∂ν := by
          rw [integral_add hsubi htt]
    _ = (∫ z, z s * z s ∂ν - ∫ z, (2 : ℝ) * (z s * z t) ∂ν) +
          ∫ z, z t * z t ∂ν := by
          rw [integral_sub hss hmul2]
    _ = (∫ z, z s * z s ∂ν - 2 * ∫ z, z s * z t ∂ν) +
          ∫ z, z t * z t ∂ν := by
          rw [integral_const_mul]
    _ = (intervalMin e s s - 2 * intervalMin e s t) + intervalMin e t t := by
          rw [hc s s, hc s t, hc t t]
    _ = codingDist e s t := by
          simp only [intervalMin_self, codingDist]
          ring

private lemma e_eq_of_codingDist_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) : e s = e t := by
  have h1 := intervalMin_le_left e s t
  have h2 := intervalMin_le_right e s t
  rw [codingDist] at h
  linarith

private lemma intervalMin_left_eq_of_codingDist_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) : intervalMin e s t = e s := by
  have h1 := intervalMin_le_left e s t
  have h2 := intervalMin_le_right e s t
  rw [codingDist] at h
  linarith

private lemma intervalMin_right_eq_of_codingDist_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) : intervalMin e s t = e t := by
  have h1 := intervalMin_le_left e s t
  have h2 := intervalMin_le_right e s t
  rw [codingDist] at h
  linarith

/-- If the labels satisfy a Hölder bound for the coding distance, they are continuous along every
arc of the coded tree. -/
theorem continuousOn_treeArc_of_holder {e : C(I, ℝ)} (h0 : e 0 = 0)
    (he : ∀ t, 0 ≤ e t) {z : C(I, ℝ)} {C : ℝ}
    (h : ∀ s t : I, |z s - z t| ≤ C * codingDist e s t ^ (1 / 4 : ℝ))
    (q₁ q₂ : I) :
    ContinuousOn (fun x : ℝ => z (treeArc e q₁ q₂ x)) (Icc 0 (codingDist e q₁ q₂)) := by
  let C' : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hholder : HolderOnWith C' (1 / 4 : ℝ≥0)
      (fun x : ℝ => z (treeArc e q₁ q₂ x)) (Icc 0 (codingDist e q₁ q₂)) := by
    intro x hx y hy
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_nnreal_eq,
      ENNReal.ofReal_rpow_of_nonneg (x := |x - y|) (p := ((1 / 4 : ℝ≥0) : ℝ))
        (abs_nonneg _) (by norm_num),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg C')]
    apply ENNReal.ofReal_le_ofReal
    have hdist := isTreeArc_treeArc h0 he q₁ q₂ x hx y hy
    calc |z (treeArc e q₁ q₂ x) - z (treeArc e q₁ q₂ y)|
        ≤ C * codingDist e (treeArc e q₁ q₂ x) (treeArc e q₁ q₂ y) ^ (1 / 4 : ℝ) :=
          h (treeArc e q₁ q₂ x) (treeArc e q₁ q₂ y)
      _ = C * |x - y| ^ (1 / 4 : ℝ) := by rw [hdist]
      _ ≤ (C' : ℝ) * |x - y| ^ (1 / 4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
          exact le_max_left C 0
  exact hholder.continuousOn (by norm_num : (0 : ℝ≥0) < (1 / 4 : ℝ≥0))

/-- On every arc `treeArc e q₁ q₂` with `q₁, q₂ ∈ Q`, the labels `z` are monotone on no subinterval,
drop below their first value immediately, and attain the minimum over a subinterval at most once in
its interior. -/
def DenseArcProps (e z : C(I, ℝ)) (Q : Set I) : Prop :=
  ∀ p : Q × Q,
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ codingDist e (p.1 : I) (p.2 : I) →
      ¬ MonotoneOn (fun x => z (treeArc e (p.1 : I) (p.2 : I) x)) (Icc a b) ∧
      ¬ AntitoneOn (fun x => z (treeArc e (p.1 : I) (p.2 : I) x)) (Icc a b)) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ codingDist e (p.1 : I) (p.2 : I) →
      ∃ x ∈ Ioc 0 δ,
        z (treeArc e (p.1 : I) (p.2 : I) x) <
          z (treeArc e (p.1 : I) (p.2 : I) 0)) ∧
    (∀ a b x y : ℝ, 0 ≤ a → a < x → x < y → y < b →
      b ≤ codingDist e (p.1 : I) (p.2 : I) →
      z (treeArc e (p.1 : I) (p.2 : I) x) =
        z (treeArc e (p.1 : I) (p.2 : I) y) →
      ∃ w ∈ Icc a b,
        z (treeArc e (p.1 : I) (p.2 : I) w) <
          z (treeArc e (p.1 : I) (p.2 : I) x))

/-- On the arcs from the branch time of each pair in `Q` to each time of `Q`, the label drops at
once below its value at the branch time. -/
def BranchArcProps (e z : C(I, ℝ)) (Q : Set I) : Prop :=
  ∀ p : Q × Q,
    let c : I := ancestorTime e (p.1 : I) (intervalMin e (p.1 : I) (p.2 : I))
    ∀ q : Q, ∀ δ : ℝ, 0 < δ → δ ≤ codingDist e c (q : I) →
      ∃ x ∈ Ioc 0 δ, z (treeArc e c (q : I) x) < z c

private lemma ae_arc_triple {e : C(I, ℝ)} (h0 : e 0 = 0)
    (he : ∀ t, 0 ≤ e t) {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t)
    (hHolder : ∀ᵐ z ∂ν, ∃ C : ℝ,
      ∀ s t : I, |z s - z t| ≤ C * codingDist e s t ^ (1 / 4 : ℝ))
    (s t : I) :
    ∀ᵐ z ∂ν,
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ codingDist e s t →
        ¬ MonotoneOn (fun x => z (treeArc e s t x)) (Icc a b) ∧
        ¬ AntitoneOn (fun x => z (treeArc e s t x)) (Icc a b)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ codingDist e s t →
        ∃ x ∈ Ioc 0 δ, z (treeArc e s t x) < z (treeArc e s t 0)) ∧
      (∀ a b x y : ℝ, 0 ≤ a → a < x → x < y → y < b →
        b ≤ codingDist e s t →
        z (treeArc e s t x) = z (treeArc e s t y) →
        ∃ w ∈ Icc a b, z (treeArc e s t w) < z (treeArc e s t x)) := by
  let T : ℝ := codingDist e s t
  let Y : ℝ → C(I, ℝ) → ℝ := fun x z => z (treeArc e s t x)
  have hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) ν := by
    have h := hg.comp_right (fun x : Icc (0 : ℝ) T => treeArc e s t (x : ℝ))
    convert h using 3
    ext x
    rfl
  have hmY : ∀ x ∈ Icc (0 : ℝ) T, ∫ z, Y x z ∂ν = 0 := by
    intro x _
    exact hm (treeArc e s t x)
  have hvY : ∀ x ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) T,
      ∫ z, (Y x z - Y y z) ^ 2 ∂ν = |x - y| := by
    intro x hx y hy
    have hsq := integral_sq_eval_sub hg hc (treeArc e s t x) (treeArc e s t y)
    have hdist := isTreeArc_treeArc h0 he s t x hx y hy
    simpa [Y, hdist] using hsq
  have hcont : ∀ᵐ z ∂ν, ContinuousOn (fun x : ℝ => Y x z) (Icc 0 T) := by
    filter_upwards [hHolder] with z hz
    obtain ⟨C, hC⟩ := hz
    exact continuousOn_treeArc_of_holder h0 he hC s t
  have h1 := ae_forall_not_monotoneOn_of_increments (P := ν) (T := T) (Y := Y)
    hY hmY hvY
  have h2 := ae_forall_exists_lt_of_increments (P := ν) (T := T) (Y := Y)
    hY hmY hvY
  have h3 := ae_forall_exists_lt_of_eq_of_increments (P := ν) (T := T) (Y := Y)
    hY hmY hvY hcont
  filter_upwards [h1, h2, h3] with z h1z h2z h3z
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hab hb
    simpa [Y, T] using h1z a b ha hab hb
  · intro δ hδ hδT
    simpa [Y, T] using h2z δ hδ hδT
  · intro a b x y ha hax hxy hyb hb hxyeq
    have hxyeq' : Y x z = Y y z := by simpa [Y] using hxyeq
    simpa [Y, T] using h3z a b x y ha hax hxy hyb hb hxyeq'

/-- The three almost sure properties along the arcs between pairs of times in a countable
set `Q`. -/
theorem ae_forall_densePairs {e : C(I, ℝ)} (h0 : e 0 = 0)
    {K α : ℝ≥0} (hα : 0 < α) (heH : HolderWith K α e) {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t)
    {Q : Set I} (hQcount : Q.Countable) :
    ∀ᵐ z ∂ν, DenseArcProps e z Q := by
  have : Countable Q := hQcount.to_subtype
  have he : ∀ t, 0 ≤ e t := nonneg_of_covariance hc
  have hHolder : ∀ᵐ z ∂ν, ∃ C : ℝ,
      ∀ s t : I, |z s - z t| ≤ C * codingDist e s t ^ (1 / 4 : ℝ) :=
    ae_exists_abs_sub_le_codingDist_rpow hα heH hg hm hc (β := (1 / 4 : ℝ))
      (by norm_num) (by norm_num)
  simp only [DenseArcProps]
  rw [ae_all_iff]
  rintro ⟨⟨s, _⟩, ⟨t, _⟩⟩
  simpa using ae_arc_triple h0 he hg hm hc hHolder s t

private lemma monotoneOn_treeArc_of_monotoneOn {e : C(I, ℝ)} {z : C(I, ℝ)}
    {f : ℝ → I} {a b a' b' u : ℝ} {q₁ q₂ : I}
    (hEq : ∀ s t : I, codingDist e s t = 0 → z s = z t)
    (harc : ∀ x ∈ Icc a' b', codingDist e (f x) (treeArc e q₁ q₂ (x + u)) = 0)
    (hsub : Icc a' b' ⊆ Icc a b)
    (hmono : MonotoneOn (fun x => z (f x)) (Icc a b)) :
    MonotoneOn (fun x => z (treeArc e q₁ q₂ x)) (Icc (a' + u) (b' + u)) := by
  intro X hX Y hY hXY
  have hx : X - u ∈ Icc a' b' := by
    constructor <;> linarith [hX.1, hX.2]
  have hy : Y - u ∈ Icc a' b' := by
    constructor <;> linarith [hY.1, hY.2]
  have hxy : X - u ≤ Y - u := by linarith
  have hle : z (f (X - u)) ≤ z (f (Y - u)) := hmono (hsub hx) (hsub hy) hxy
  have hXeq : z (treeArc e q₁ q₂ X) = z (f (X - u)) := by
    have hd := harc (X - u) hx
    have harg : X - u + u = X := by ring
    rw [harg] at hd
    exact (hEq (f (X - u)) (treeArc e q₁ q₂ X) hd).symm
  have hYeq : z (treeArc e q₁ q₂ Y) = z (f (Y - u)) := by
    have hd := harc (Y - u) hy
    have harg : Y - u + u = Y := by ring
    rw [harg] at hd
    exact (hEq (f (Y - u)) (treeArc e q₁ q₂ Y) hd).symm
  dsimp only
  rwa [hXeq, hYeq]

private lemma antitoneOn_treeArc_of_antitoneOn {e : C(I, ℝ)} {z : C(I, ℝ)}
    {f : ℝ → I} {a b a' b' u : ℝ} {q₁ q₂ : I}
    (hEq : ∀ s t : I, codingDist e s t = 0 → z s = z t)
    (harc : ∀ x ∈ Icc a' b', codingDist e (f x) (treeArc e q₁ q₂ (x + u)) = 0)
    (hsub : Icc a' b' ⊆ Icc a b)
    (hanti : AntitoneOn (fun x => z (f x)) (Icc a b)) :
    AntitoneOn (fun x => z (treeArc e q₁ q₂ x)) (Icc (a' + u) (b' + u)) := by
  intro X hX Y hY hXY
  have hx : X - u ∈ Icc a' b' := by
    constructor <;> linarith [hX.1, hX.2]
  have hy : Y - u ∈ Icc a' b' := by
    constructor <;> linarith [hY.1, hY.2]
  have hxy : X - u ≤ Y - u := by linarith
  have hle : z (f (Y - u)) ≤ z (f (X - u)) := hanti (hsub hx) (hsub hy) hxy
  have hXeq : z (treeArc e q₁ q₂ X) = z (f (X - u)) := by
    have hd := harc (X - u) hx
    have harg : X - u + u = X := by ring
    rw [harg] at hd
    exact (hEq (f (X - u)) (treeArc e q₁ q₂ X) hd).symm
  have hYeq : z (treeArc e q₁ q₂ Y) = z (f (Y - u)) := by
    have hd := harc (Y - u) hy
    have harg : Y - u + u = Y := by ring
    rw [harg] at hd
    exact (hEq (f (Y - u)) (treeArc e q₁ q₂ Y) hd).symm
  dsimp only
  rwa [hXeq, hYeq]

private lemma exists_mem_dense_Ioo {Q : Set I} (hQ : Dense Q) {x y : I} (hxy : x < y) :
    ∃ q ∈ Q, x < q ∧ q < y := by
  let m : I := ⟨((x : ℝ) + (y : ℝ)) / 2, by
    constructor
    · have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.2.1
      have hy0 : (0 : ℝ) ≤ (y : ℝ) := y.2.1
      linarith
    · have hx1 : (x : ℝ) ≤ 1 := x.2.2
      have hy1 : (y : ℝ) ≤ 1 := y.2.2
      linarith⟩
  have hxyR : (x : ℝ) < (y : ℝ) := by exact_mod_cast hxy
  have hxm : x < m := by
    change (x : ℝ) < ((x : ℝ) + (y : ℝ)) / 2
    linarith
  have hmy : m < y := by
    change ((x : ℝ) + (y : ℝ)) / 2 < (y : ℝ)
    linarith
  obtain ⟨q, hqQ, hqmem⟩ :=
    hQ.exists_mem_open (U := Ioo x y) isOpen_Ioo ⟨m, hxm, hmy⟩
  exact ⟨q, hqQ, hqmem.1, hqmem.2⟩

private lemma intervalMin_eq_of_codingDist_zero_between {e : C(I, ℝ)} {r s t q₁ q₂ : I}
    (hrq₁ : r ≤ q₁) (hq₁s : q₁ ≤ s) (hsq₂ : s ≤ q₂) (hq₂t : q₂ ≤ t)
    (hdrs : codingDist e r s = 0) (hdst : codingDist e s t = 0) :
    intervalMin e q₁ q₂ = e s := by
  apply le_antisymm
  · exact intervalMin_le e q₁ q₂ (Set.mem_uIcc.mpr (Or.inl ⟨hq₁s, hsq₂⟩))
  · apply le_intervalMin
    intro u hu
    rw [Set.uIcc_of_le (hq₁s.trans hsq₂)] at hu
    rcases le_total u s with hus | hsu
    · have hu_rs : u ∈ Set.uIcc r s :=
        Set.mem_uIcc.mpr (Or.inl ⟨hrq₁.trans hu.1, hus⟩)
      have hmin : intervalMin e r s = e s := intervalMin_right_eq_of_codingDist_zero hdrs
      rw [← hmin]
      exact intervalMin_le e r s hu_rs
    · have hu_st : u ∈ Set.uIcc s t :=
        Set.mem_uIcc.mpr (Or.inl ⟨hsu, hu.2.trans hq₂t⟩)
      have hmin : intervalMin e s t = e s := intervalMin_left_eq_of_codingDist_zero hdst
      rw [← hmin]
      exact intervalMin_le e s t hu_st

private noncomputable def branchTime (e : C(I, ℝ)) (q₁ q₂ : I) : I :=
  ancestorTime e q₁ (intervalMin e q₁ q₂)

/-- The deterministic extension of the arc properties from a dense set to all arcs. -/
theorem isTreeArc_not_monotoneOn_of_denseArcProps {e z : C(I, ℝ)} (h0 : e 0 = 0)
    (he_nonneg : ∀ t, 0 ≤ e t) {Q : Set I} (hQ : Dense Q)
    (hEq : ∀ s t : I, codingDist e s t = 0 → z s = z t)
    (hPairs : DenseArcProps e z Q) :
    ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc e f a b →
      ¬ MonotoneOn (fun x => z (f x)) (Icc a b) ∧
        ¬ AntitoneOn (fun x => z (f x)) (Icc a b) := by
  intro f a b hab hf
  let a' : ℝ := a + (b - a) / 4
  let b' : ℝ := a + (b - a) / 2
  have ha' : a < a' := by dsimp [a']; linarith
  have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have hab' : a' ≤ b' := ha'b'.le
  have hb' : b' < b := by dsimp [b']; linarith
  obtain ⟨q₁, hq₁, q₂, hq₂, u, h0u, hbu, harc⟩ :=
    IsTreeArc.exists_mem_codingDist_treeArc h0 he_nonneg hQ hf ha' hab' hb'
  have hnot := (hPairs (⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩)).1 (a' + u) (b' + u)
    (by linarith) (by linarith [ha'b']) hbu
  have hsub : Icc a' b' ⊆ Icc a b := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  constructor
  · intro hmono
    exact hnot.1 (monotoneOn_treeArc_of_monotoneOn hEq harc hsub hmono)
  · intro hanti
    exact hnot.2 (antitoneOn_treeArc_of_antitoneOn hEq harc hsub hanti)

/-- The deterministic extension of the property that the minimum over an arc is attained at most
once in the interior. -/
theorem isTreeArc_exists_lt_of_eq_of_denseArcProps {e z : C(I, ℝ)} (h0 : e 0 = 0)
    (he_nonneg : ∀ t, 0 ≤ e t) {Q : Set I} (hQ : Dense Q)
    (hEq : ∀ s t : I, codingDist e s t = 0 → z s = z t)
    (hPairs : DenseArcProps e z Q) :
    ∀ (f : ℝ → I) (a b : ℝ), IsTreeArc e f a b → ∀ x y,
      a < x → x < y → y < b → z (f x) = z (f y) →
      ∃ w ∈ Icc a b, z (f w) < z (f x) := by
  intro f a b hf x y hax hxy hyb hzxy
  let a' : ℝ := (a + x) / 2
  let b' : ℝ := (y + b) / 2
  have ha' : a < a' := by dsimp [a']; linarith
  have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have hab' : a' ≤ b' := ha'b'.le
  have hb' : b' < b := by dsimp [b']; linarith
  have ha'x : a' < x := by dsimp [a']; linarith
  have hyb' : y < b' := by dsimp [b']; linarith
  obtain ⟨q₁, hq₁, q₂, hq₂, u, h0u, hbu, harc⟩ :=
    IsTreeArc.exists_mem_codingDist_treeArc h0 he_nonneg hQ hf ha' hab' hb'
  have hxmem : x ∈ Icc a' b' := ⟨ha'x.le, (hxy.trans hyb').le⟩
  have hymem : y ∈ Icc a' b' := ⟨(ha'x.trans hxy).le, hyb'.le⟩
  have hfx : z (f x) = z (treeArc e q₁ q₂ (x + u)) := hEq _ _ (harc x hxmem)
  have hfy : z (f y) = z (treeArc e q₁ q₂ (y + u)) := hEq _ _ (harc y hymem)
  have hYeq : z (treeArc e q₁ q₂ (x + u)) = z (treeArc e q₁ q₂ (y + u)) := by
    rw [← hfx, ← hfy, hzxy]
  have hloc := (hPairs (⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩)).2.2
    (a' + u) (b' + u) (x + u) (y + u)
    (by linarith) (by linarith [ha'x]) (by linarith [hxy]) (by linarith [hyb']) hbu hYeq
  obtain ⟨w', hw'mem, hw'lt⟩ := hloc
  refine ⟨w' - u, ?_, ?_⟩
  · constructor
    · linarith [ha', hw'mem.1]
    · linarith [hb', hw'mem.2]
  · have hwmem : w' - u ∈ Icc a' b' := by
      constructor <;> linarith [hw'mem.1, hw'mem.2]
    have hfw : z (f (w' - u)) = z (treeArc e q₁ q₂ (w' - u + u)) :=
      hEq _ _ (harc (w' - u) hwmem)
    have harg : w' - u + u = w' := by ring
    rw [harg] at hfw
    rw [hfw, hfx]
    exact hw'lt

/-- The deterministic extension of the immediate drop below the first value, given the property
on a dense set of arcs starting at the given point. -/
theorem isTreeArc_exists_lt_at_of_dense {e z : C(I, ℝ)} (h0 : e 0 = 0)
    (he_nonneg : ∀ t, 0 ≤ e t) {Q : Set I} (hQ : Dense Q) {c : I}
    (hEq : ∀ s t : I, codingDist e s t = 0 → z s = z t)
    (hDesc : ∀ q ∈ Q, ∀ δ : ℝ, 0 < δ → δ ≤ codingDist e c q →
      ∃ x ∈ Ioc 0 δ, z (treeArc e c q x) < z c) :
    ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc e f a b →
      codingDist e (f a) c = 0 → ∃ w ∈ Ioc a b, z (f w) < z c := by
  intro f a b hab hf hc0
  let b' : ℝ := (a + b) / 2
  have hab' : a ≤ b' := by dsimp [b']; linarith
  have hb' : b' < b := by dsimp [b']; linarith
  obtain ⟨q, hqQ, hδ_le, harc⟩ :=
    IsTreeArc.exists_mem_codingDist_treeArc_left h0 he_nonneg hQ hf hc0 hab' hb'
  have hδpos : 0 < b' - a := by dsimp [b']; linarith
  obtain ⟨x, hxmem, hxlt⟩ := hDesc q hqQ (b' - a) hδpos hδ_le
  have hx0 : 0 < x := hxmem.1
  have hxle : x ≤ b' - a := hxmem.2
  refine ⟨a + x, ?_, ?_⟩
  · constructor
    · linarith
    · dsimp [b'] at hxle
      linarith
  · have hwmem : a + x ∈ Icc a b' := by
      constructor
      · linarith
      · dsimp [b'] at hxle ⊢
        linarith
    have hfw := hEq _ _ (harc (a + x) hwmem)
    have harg : a + x - a = x := by ring
    rw [harg] at hfw
    rw [hfw]
    exact hxlt

/-- At branch points, the label drops immediately on every arc starting there. -/
theorem branch_isTreeArc_exists_lt_of_denseBranch {e z : C(I, ℝ)} (h0 : e 0 = 0)
    (he_nonneg : ∀ t, 0 ≤ e t) {Q : Set I} (hQ : Dense Q)
    (hEq : ∀ s t : I, codingDist e s t = 0 → z s = z t)
    (hBranch : BranchArcProps e z Q) :
    ∀ r s t : I, r < s → s < t → codingDist e r s = 0 → codingDist e s t = 0 →
      ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc e f a b →
        codingDist e (f a) s = 0 → ∃ w ∈ Ioc a b, z (f w) < z s := by
  intro r s t hrs hst hdrs hdst f a b hab hf hfa_s
  obtain ⟨q₁, hq₁, hrq₁, hq₁s⟩ := exists_mem_dense_Ioo hQ hrs
  obtain ⟨q₂, hq₂, hsq₂, hq₂t⟩ := exists_mem_dense_Ioo hQ hst
  let p : Q × Q := (⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩)
  let c : I := branchTime e q₁ q₂
  have hmin : intervalMin e q₁ q₂ = e s :=
    intervalMin_eq_of_codingDist_zero_between hrq₁.le hq₁s.le hsq₂.le hq₂t.le hdrs hdst
  have hs_le_q₁ : e s ≤ e q₁ := by
    rw [← hmin]
    exact intervalMin_le_left e q₁ q₂
  have hc_height : e c = e s := by
    dsimp [c, branchTime]
    rw [hmin]
    exact apply_ancestorTime h0 (he_nonneg s) hs_le_q₁
  have hc_le_q₁ : c ≤ q₁ := by
    dsimp [c, branchTime]
    exact ancestorTime_le e q₁ (intervalMin e q₁ q₂)
  have hr_mem : r ∈ {u : I | u ≤ q₁ ∧ e u ≤ intervalMin e q₁ q₂} := by
    refine ⟨hrq₁.le, ?_⟩
    rw [hmin]
    exact (e_eq_of_codingDist_zero hdrs).le
  have hbdd : BddAbove {u : I | u ≤ q₁ ∧ e u ≤ intervalMin e q₁ q₂} :=
    ⟨q₁, by rintro u ⟨hu, _⟩; exact hu⟩
  have hr_le_c : r ≤ c := by
    dsimp [c, branchTime, ancestorTime]
    exact le_csSup hbdd hr_mem
  have hcs_le : c ≤ s := hc_le_q₁.trans hq₁s.le
  have hmin_cs : intervalMin e c s = e s := by
    apply le_antisymm (intervalMin_le_right e c s)
    apply le_intervalMin
    intro u hu
    rw [Set.uIcc_of_le hcs_le] at hu
    have hu_rs : u ∈ Set.uIcc r s :=
      Set.mem_uIcc.mpr (Or.inl ⟨hr_le_c.trans hu.1, hu.2⟩)
    have hmin_rs : intervalMin e r s = e s :=
      intervalMin_right_eq_of_codingDist_zero hdrs
    rw [← hmin_rs]
    exact intervalMin_le e r s hu_rs
  have hdcs : codingDist e c s = 0 := by
    rw [codingDist, hc_height, hmin_cs]
    ring
  have hzc : z c = z s := hEq c s hdcs
  have hsc : codingDist e s c = 0 := by rwa [codingDist_comm]
  have hfac : codingDist e (f a) c = 0 := by
    have htri := codingDist_triangle e (f a) s c
    rw [hfa_s, hsc, add_zero] at htri
    exact le_antisymm htri (codingDist_nonneg e (f a) c)
  have hDesc_c : ∀ q ∈ Q, ∀ δ : ℝ, 0 < δ → δ ≤ codingDist e c q →
      ∃ x ∈ Ioc 0 δ, z (treeArc e c q x) < z c := by
    intro q hq δ hδ hδle
    simpa [p, c, branchTime] using hBranch p ⟨q, hq⟩ δ hδ hδle
  obtain ⟨w, hwmem, hwlt⟩ :=
    isTreeArc_exists_lt_at_of_dense h0 he_nonneg hQ hEq hDesc_c f a b hab hf hfac
  exact ⟨w, hwmem, by rwa [hzc] at hwlt⟩

/-- **The labels are monotone on no arc of the tree.** Here and below, `e` is Hölder
continuous with `e 0 = 0`, and `z` is a centred Gaussian process with continuous paths and
covariance `min_{[s,t]} e`. -/
theorem ae_forall_isTreeArc_not_monotoneOn {e : C(I, ℝ)} (h0 : e 0 = 0) {K α : ℝ≥0}
    (hα : 0 < α) (he : HolderWith K α e) {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) :
    ∀ᵐ z ∂ν, ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc e f a b →
      ¬ MonotoneOn (fun x => z (f x)) (Icc a b) ∧
        ¬ AntitoneOn (fun x => z (f x)) (Icc a b) := by
  classical
  have he_nonneg : ∀ t, 0 ≤ e t := nonneg_of_covariance hc
  obtain ⟨Q, hQcount, hQdense⟩ := TopologicalSpace.exists_countable_dense (α := I)
  have hEq := ae_forall_eq_of_codingDist_eq_zero hα he hg hm hc
  have hPairs := ae_forall_densePairs h0 hα he hg hm hc hQcount
  filter_upwards [hEq, hPairs] with z hzEq hzPairs
  exact isTreeArc_not_monotoneOn_of_denseArcProps h0 he_nonneg hQdense hzEq hzPairs

/-- **On an arc of the tree, the least label is attained at most once in the interior.** -/
theorem ae_forall_isTreeArc_exists_lt_of_eq {e : C(I, ℝ)} (h0 : e 0 = 0) {K α : ℝ≥0}
    (hα : 0 < α) (he : HolderWith K α e) {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) :
    ∀ᵐ z ∂ν, ∀ (f : ℝ → I) (a b : ℝ), IsTreeArc e f a b → ∀ x y,
      a < x → x < y → y < b → z (f x) = z (f y) →
      ∃ w ∈ Icc a b, z (f w) < z (f x) := by
  classical
  have he_nonneg : ∀ t, 0 ≤ e t := nonneg_of_covariance hc
  obtain ⟨Q, hQcount, hQdense⟩ := TopologicalSpace.exists_countable_dense (α := I)
  have hEq := ae_forall_eq_of_codingDist_eq_zero hα he hg hm hc
  have hPairs := ae_forall_densePairs h0 hα he hg hm hc hQcount
  filter_upwards [hEq, hPairs] with z hzEq hzPairs
  exact isTreeArc_exists_lt_of_eq_of_denseArcProps h0 he_nonneg hQdense hzEq hzPairs

/-- On every arc that starts at the point of a given time, the label goes at once below its
first value. -/
theorem ae_forall_isTreeArc_exists_lt {e : C(I, ℝ)} (h0 : e 0 = 0) {K α : ℝ≥0}
    (hα : 0 < α) (he : HolderWith K α e) {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) (c : I) :
    ∀ᵐ z ∂ν, ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc e f a b →
      codingDist e (f a) c = 0 → ∃ w ∈ Ioc a b, z (f w) < z c := by
  classical
  have he_nonneg : ∀ t, 0 ≤ e t := nonneg_of_covariance hc
  obtain ⟨Q, hQcount, hQdense⟩ := TopologicalSpace.exists_countable_dense (α := I)
  let Qc : Set I := insert c Q
  have hQc_count : Qc.Countable := hQcount.insert c
  have hEq := ae_forall_eq_of_codingDist_eq_zero hα he hg hm hc
  have hPairs := ae_forall_densePairs h0 hα he hg hm hc hQc_count
  filter_upwards [hEq, hPairs] with z hzEq hzPairs
  have hDesc : ∀ q ∈ Q, ∀ δ : ℝ, 0 < δ → δ ≤ codingDist e c q →
      ∃ x ∈ Ioc 0 δ, z (treeArc e c q x) < z c := by
    intro q hq δ hδ hδle
    have hqC : q ∈ Qc := Or.inr hq
    have hpair := hzPairs (⟨c, Or.inl rfl⟩, ⟨q, hqC⟩)
    obtain ⟨x, hxmem, hxlt⟩ := hpair.2.1 δ hδ hδle
    have h0 := hzEq _ _ (codingDist_treeArc_zero (e := e) c q)
    rw [h0] at hxlt
    exact ⟨x, hxmem, hxlt⟩
  exact isTreeArc_exists_lt_at_of_dense h0 he_nonneg hQdense hzEq hDesc

/-- **A branch point is not a point of least label on an arc through it.** For all points
coded by at least three times at once, on every arc that starts there, the label goes at once
below its first value. -/
theorem ae_forall_branch_isTreeArc_exists_lt {e : C(I, ℝ)} (h0 : e 0 = 0) {K α : ℝ≥0}
    (hα : 0 < α) (he : HolderWith K α e) {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) :
    ∀ᵐ z ∂ν, ∀ r s t : I, r < s → s < t → codingDist e r s = 0 →
      codingDist e s t = 0 →
      ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc e f a b →
        codingDist e (f a) s = 0 → ∃ w ∈ Ioc a b, z (f w) < z s := by
  classical
  have he_nonneg : ∀ t, 0 ≤ e t := nonneg_of_covariance hc
  obtain ⟨Q, hQcount, hQdense⟩ := TopologicalSpace.exists_countable_dense (α := I)
  have hEq := ae_forall_eq_of_codingDist_eq_zero hα he hg hm hc
  have hPairs := ae_forall_densePairs h0 hα he hg hm hc hQcount
  have hBranch : ∀ᵐ z ∂ν, BranchArcProps e z Q := by
    have : Countable Q := hQcount.to_subtype
    simp only [BranchArcProps]
    rw [ae_all_iff]
    intro p
    rw [ae_all_iff]
    intro q
    let c : I := ancestorTime e (p.1 : I) (intervalMin e (p.1 : I) (p.2 : I))
    have hcarc := ae_forall_isTreeArc_exists_lt h0 hα he hg hm hc c
    filter_upwards [hcarc] with z hz
    intro δ hδ hδle
    have harc : IsTreeArc e (treeArc e c (q : I)) 0 δ := by
      intro x hx y hy
      exact isTreeArc_treeArc h0 he_nonneg c (q : I) x
        ⟨hx.1, hx.2.trans hδle⟩ y ⟨hy.1, hy.2.trans hδle⟩
    have h0c : codingDist e (treeArc e c (q : I) 0) c = 0 :=
      codingDist_treeArc_zero c (q : I)
    exact hz (treeArc e c (q : I)) 0 δ hδ harc h0c
  filter_upwards [hEq, hBranch] with z hzEq hzBranch
  exact branch_isTreeArc_exists_lt_of_denseBranch h0 he_nonneg hQdense hzEq hzBranch
end BrownianMap

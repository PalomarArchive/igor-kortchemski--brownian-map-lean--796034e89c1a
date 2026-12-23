/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.CornerSpace
public import BrownianMap.Probability.Uniform
public import BrownianMap.Quadrangulations.Correspondence.Coding
public import BrownianMap.Quadrangulations.Correspondence.Pointing
public import BrownianMap.Quadrangulations.RootedLaw
import all BrownianMap.Quadrangulations.Rooted
import all BrownianMap.Quadrangulations.CornerTable

/-!
# The law of the vertex set of a uniform rooted quadrangulation

The vertex set of the map coded by the mobile of a tree with increments is isometric to the graph
drawn from the corners of the tree. Hence the rescaled vertex set of a uniform rooted
quadrangulation with `n` faces has the same law as the rescaled vertex set of the graph drawn from
the corners of a uniform tree with `n` edges and increments.
-/

@[expose] public section

open MeasureTheory BGW BGW.MetricMeasure BGW.RandomMaps
open scoped ENNReal

namespace BrownianMap

/-- Every set of rooted pointed quadrangulations is measurable: there are finitely many of them. -/
local instance instMeasurableSpaceRootedPointedQuadrangulation (n : ℕ) :
    MeasurableSpace (RootedPointedQuadrangulation n) := ⊤

/-- The mass of a set under the uniform law is its cardinality divided by the cardinality of the
whole type. -/
private lemma uniformLaw_apply {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) :
    (uniformLaw α : Measure α) s = (Nat.card s : ℝ≥0∞) / Nat.card α := by
  classical
  let _ := Fintype.ofFinite α
  have hcard : Nat.card s = Fintype.card s := Nat.card_eq_fintype_card
  have hcardα : Nat.card α = Fintype.card α := Nat.card_eq_fintype_card
  rw [hcard, hcardα]
  change @Measure.uniformOfFinset α _ (@Finset.univ α (Fintype.ofFinite α)) s = _
  rw [Measure.uniformOfFinset_apply]
  have hfilt : (Finset.univ.filter (fun x : α => x ∈ s)) = s.toFinset := by
    ext x; simp
  have hu : (Finset.univ : Finset α).card = Fintype.card α := Finset.card_univ
  rw [hu]
  congr 1
  rw [← Set.toFinset_card s, ← hfilt]

/-- A map between finite types whose fibres all have the same positive cardinality pushes the
uniform law to the uniform law. -/
private lemma uniformLaw_map_eq_of_fibre_card {α β : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : α → β) (hp : Measurable p)
    (c : ℕ) (hc : 0 < c) (hfib : ∀ b, Nat.card {a : α // p a = b} = c) :
    ((uniformLaw α : Measure α).map p) = (uniformLaw β : Measure β) := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [Measure.ext_iff_singleton]
  intro b
  have hmble : MeasurableSet (p ⁻¹' {b}) := hp (measurableSet_singleton b)
  rw [Measure.map_apply hp (measurableSet_singleton b)]
  rw [uniformLaw_apply (p ⁻¹' {b}), uniformLaw_apply {b}]
  have hfib' (b : β) : Fintype.card {a : α // p a = b} = c := by
    rw [← Nat.card_eq_fintype_card]
    exact hfib b
  have hcardα : Fintype.card α = c * Fintype.card β := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p), Fintype.card_sigma]
    simp_rw [hfib']
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact Nat.mul_comm _ _
  have hcardα' : Nat.card α = c * Nat.card β := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact hcardα
  have hcard_sub : Nat.card (p ⁻¹' {b}) = c := by
    change Nat.card {a : α // p a = b} = c
    exact hfib b
  have hcard_b : Nat.card ({b} : Set β) = 1 := by
    rw [Nat.card_eq_fintype_card]
    simp
  rw [hcard_sub, hcard_b, hcardα', Nat.cast_mul, Nat.cast_one]
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hct : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top c
  rw [show (c : ℝ≥0∞) / ((c : ℝ≥0∞) * (Nat.card β : ℝ≥0∞)) =
      ((c : ℝ≥0∞) * 1) / ((c : ℝ≥0∞) * (Nat.card β : ℝ≥0∞)) by rw [mul_one]]
  rw [ENNReal.mul_div_mul_left 1 (Nat.card β : ℝ≥0∞) hc0 hct]

/-- Forget the distinguished vertex of a rooted pointed quadrangulation. -/
private noncomputable def forgetPointQuad (n : ℕ) :
    RootedPointedQuadrangulation n → RootedQuadrangulation n :=
  fun P =>
    ⟨forgetPoint P.1, by
      obtain ⟨R, hR, hfaces⟩ := P.2
      refine ⟨R.forgetPoint, ?_, by
        rw [RawOrientedPointedMap.forgetPoint_rotation]
        exact hfaces⟩
      rw [← hR, forgetPoint_ofRaw]⟩

/-- Every rooted quadrangulation with `n` faces has `n + 2` pointings. -/
private lemma card_forgetPointQuad_fibre (n : ℕ) (b : RootedQuadrangulation n) :
    Nat.card {P : RootedPointedQuadrangulation n // forgetPointQuad n P = b} = n + 2 := by
  classical
  obtain ⟨R, hR, hfaces⟩ := b.2
  let f : OrbitClass R.rotation.vertex →
      {P : RootedPointedQuadrangulation n // forgetPointQuad n P = b} := fun w =>
    let Q : RawOrientedPointedMap (2 * n) :=
      { rotation := R.rotation, rootDart := R.rootDart, point := w }
    let P : RootedPointedQuadrangulation n :=
      ⟨OrientedRootedPointedBipartiteMap.ofRaw Q, ⟨Q, rfl, by exact hfaces⟩⟩
    ⟨P, Subtype.ext (by
      change forgetPoint (OrientedRootedPointedBipartiteMap.ofRaw Q) = b.1
      rw [← hR, forgetPoint_ofRaw]
      apply OrientedRootedBipartiteMap.ofRaw_eq_iff.mpr
      rw [OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff]
      refine ⟨Equiv.refl _, ?_, ?_, ?_⟩
      · intro d
        dsimp only [Q]
        simp [RawOrientedPointedMap.forgetPoint_rotation]
      · intro d
        dsimp only [Q]
        simp [RawOrientedPointedMap.forgetPoint_rotation]
      · dsimp only [Q]
        simp [RawOrientedPointedMap.forgetPoint_rootDart])⟩
  have hf_inj : Function.Injective f := by
    intro w w' h
    have hval : (f w).1 = (f w').1 := congrArg Subtype.val h
    have hq : (f w).1.1 = (f w').1.1 := congrArg Subtype.val hval
    exact (card_vertex_and_injective R hfaces).2 hq
  have hf_surj : Function.Surjective f := by
    rintro ⟨P, hP⟩
    obtain ⟨S, hS⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective P.1
    have hP' : forgetPoint P.1 = b.1 := congrArg Subtype.val hP
    have hroot : OrientedRootedBipartiteMap.ofRaw S.forgetPoint =
        OrientedRootedBipartiteMap.ofRaw R := by
      calc OrientedRootedBipartiteMap.ofRaw S.forgetPoint
          = forgetPoint (OrientedRootedPointedBipartiteMap.ofRaw S) := by
              rw [forgetPoint_ofRaw]
        _ = forgetPoint P.1 := by rw [hS]
        _ = b.1 := hP'
        _ = OrientedRootedBipartiteMap.ofRaw R := hR.symm
    obtain ⟨e, hα, hσ, hr⟩ :=
      OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp
        (OrientedRootedBipartiteMap.ofRaw_eq_iff.mp hroot)
    simp only [RawOrientedPointedMap.forgetPoint_rotation,
      RawOrientedPointedMap.forgetPoint_rootDart] at hα hσ hr
    obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep S.point
    let w : OrbitClass R.rotation.vertex := orbit R.rotation.vertex (e d₀)
    refine ⟨w, Subtype.ext ?_⟩
    apply Subtype.ext
    change OrientedRootedPointedBipartiteMap.ofRaw
      { rotation := R.rotation, rootDart := R.rootDart, point := w } = P.1
    rw [← hS]
    rw [OrientedRootedPointedBipartiteMap.ofRaw_eq_iff,
      OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff]
    have hα' : ∀ d, e.symm (R.rotation.edge d) = S.rotation.edge (e.symm d) := by
      intro d
      apply e.injective
      rw [Equiv.apply_symm_apply, hα, Equiv.apply_symm_apply]
    have hσ' : ∀ d, e.symm (R.rotation.vertex d) = S.rotation.vertex (e.symm d) := by
      intro d
      apply e.injective
      rw [Equiv.apply_symm_apply, hσ, Equiv.apply_symm_apply]
    have hroot' : e.symm R.rootDart = S.rootDart := by
      rw [← hr, Equiv.symm_apply_apply]
    refine ⟨e.symm, hα', hσ', hroot', ?_⟩
    intro d hd
    dsimp only [w] at hd
    have hsc : R.rotation.vertex.SameCycle d (e d₀) := Quotient.exact hd
    have hsc' : S.rotation.vertex.SameCycle (e.symm d) (e.symm (e d₀)) :=
      sameCycle_map e.symm hσ' hsc
    rw [Equiv.symm_apply_apply] at hsc'
    exact (Quotient.sound hsc').trans hd₀
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm.trans
    (card_vertex_and_injective R hfaces).1

/-- The vertex set of the map coded by the mobile of a tree with increments, rescaled, with the
uniform probability measure, is the vertex set of the graph drawn from the corners of the tree. -/
theorem IncrementTreeWithEdges.scale_rotationSpace_eq {n : ℕ} [NeZero n]
    (hn : 2 ≤ 2 * n + 1) (T : IncrementTreeWithEdges n) (ε : Bool)
    (R : RawOrientedPointedMap (2 * n))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T.mobileCell ε).1) :
    MeasuredGHSpace.scale (distanceScale n) (distanceScale_pos n)
      (toMeasuredGHSpace (rotationSpace R.rotation)) = T.cornerSpace := by
  unfold IncrementTreeWithEdges.cornerSpace
  congr 1
  obtain ⟨f, hf⟩ := IncrementTreeWithEdges.exists_iso_mapSimpleGraph hn T ε R hR
  have hcorner : (cornerGraph T.1.plane T.1.vertexLabel).Connected := by
    have hnpos : 0 < T.1.numNodes := by
      rw [T.2]
      exact Nat.pos_of_neZero n
    exact IncrementTree.connected_cornerGraph T.1 hnpos
  let E : MapVertex R.rotation ≃ᵢ CornerVertexSpace T :=
    { toFun := fun v => ⟨f v.vertex⟩
      invFun := fun w => ⟨f.symm w.vertex⟩
      left_inv := fun v => MapVertex.ext (by simp)
      right_inv := fun w => CornerVertexSpace.ext (by simp)
      isometry_toFun := Isometry.of_dist_eq fun u v => by
        rw [MapVertex.dist_eq]
        change ((cornerGraph T.1.plane T.1.vertexLabel).dist (f u.vertex) (f v.vertex) : ℝ) =
          ((mapSimpleGraph R.rotation).dist u.vertex v.vertex : ℝ)
        exact congrArg (fun k : ℕ => (k : ℝ))
          (dist_iso (connected_mapSimpleGraph R.rotation) hcorner f u.vertex v.vertex) }
  rw [MeasuredGHSpace.toMeasuredGHSpace_eq_iff]
  exact ⟨E, congrArg Subtype.val
    (uniformLaw_map_equiv E.toEquiv E.continuous.measurable)⟩

/-- The rescaled vertex set of a uniform rooted quadrangulation with `n` faces has the law of the
rescaled vertex set of the graph drawn from the corners of a uniform tree with `n` edges and
increments. -/
theorem quadrangulationSpaceLaw_eq_map_cornerSpace (n : ℕ) [NeZero n] :
    quadrangulationSpaceLaw n =
      (uniformLaw (IncrementTreeWithEdges n)).map IncrementTreeWithEdges.cornerSpace := by
  classical
  have hn : 2 ≤ 2 * n + 1 := by
    have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  obtain ⟨Φ, hΦ⟩ := exists_equiv_rootedPointedQuadrangulation hn
  let finitePointed : Finite (RootedPointedQuadrangulation n) :=
    Finite.of_equiv (IncrementTreeWithEdges n × Bool) Φ
  let nonemptyPointed : Nonempty (RootedPointedQuadrangulation n) :=
    ⟨Φ (Classical.choice (inferInstance : Nonempty (IncrementTreeWithEdges n)), false)⟩
  let q : RootedPointedQuadrangulation n → RootedQuadrangulation n := forgetPointQuad n
  let g : RootedQuadrangulation n → MeasuredGHSpace.{0} := fun M =>
    MeasuredGHSpace.scale (distanceScale n) (distanceScale_pos n) (mapSpace M.1)
  let h : IncrementTreeWithEdges n → MeasuredGHSpace.{0} :=
    IncrementTreeWithEdges.cornerSpace
  let μQ : Measure (RootedQuadrangulation n) := uniformLaw (RootedQuadrangulation n)
  let μP : Measure (RootedPointedQuadrangulation n) :=
    uniformLaw (RootedPointedQuadrangulation n)
  let μPair : Measure (IncrementTreeWithEdges n × Bool) :=
    uniformLaw (IncrementTreeWithEdges n × Bool)
  let μT : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
  have hg_meas : Measurable g := Measurable.of_discrete
  have hq_meas : Measurable q := Measurable.of_discrete
  have hΦ_meas : Measurable Φ := Measurable.of_discrete
  have h_meas : Measurable h := Measurable.of_discrete
  have hq_eq : Measure.map q μP = μQ :=
    uniformLaw_map_eq_of_fibre_card q hq_meas (n + 2) (by omega)
      (card_forgetPointQuad_fibre n)
  have hΦ_eq : Measure.map Φ μPair = μP := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val (uniformLaw_map_equiv Φ hΦ_meas)
  have hfst_eq : Measure.map Prod.fst μPair = μT := by
    refine uniformLaw_map_eq_of_fibre_card Prod.fst measurable_fst (Nat.card Bool)
      Nat.card_pos ?_
    intro T
    let e : {p : IncrementTreeWithEdges n × Bool // p.1 = T} ≃ Bool :=
      { toFun := fun p => p.1.2
        invFun := fun b => ⟨(T, b), rfl⟩
        left_inv := fun p => by
          obtain ⟨⟨T', b⟩, h⟩ := p
          change T' = T at h
          subst h
          rfl
        right_inv := fun b => rfl }
    exact Nat.card_congr e
  have hcomp : ∀ p : IncrementTreeWithEdges n × Bool,
      g (q (Φ p)) = h p.1 := by
    rintro ⟨T, ε⟩
    obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective
      ((bdgjsMap hn T.mobileCell ε).1)
    have hval : (q (Φ (T, ε))).1 =
        forgetPoint ((bdgjsMap hn T.mobileCell ε).1) := by
      change forgetPoint (Φ (T, ε)).1 = _
      rw [hΦ (T, ε)]
    have hmapSpace : mapSpace (q (Φ (T, ε))).1 =
        toMeasuredGHSpace (rotationSpace R.rotation) := by
      rw [hval, ← hR, forgetPoint_ofRaw, mapSpace_ofRaw,
        RawOrientedPointedMap.forgetPoint_rotation]
    change MeasuredGHSpace.scale (distanceScale n) (distanceScale_pos n)
        (mapSpace (q (Φ (T, ε))).1) = T.cornerSpace
    rw [hmapSpace]
    exact IncrementTreeWithEdges.scale_rotationSpace_eq hn T ε R hR
  apply Subtype.ext
  change Measure.map g μQ = Measure.map h μT
  calc
    Measure.map g μQ
        = Measure.map g (Measure.map q μP) := by rw [hq_eq]
    _ = Measure.map (g ∘ q) μP := by rw [Measure.map_map hg_meas hq_meas]
    _ = Measure.map (g ∘ q) (Measure.map Φ μPair) := by rw [hΦ_eq]
    _ = Measure.map ((g ∘ q) ∘ Φ) μPair := by
          rw [Measure.map_map (hg_meas.comp hq_meas) hΦ_meas]
    _ = Measure.map (h ∘ Prod.fst) μPair := by
          apply Measure.map_congr
          exact Filter.Eventually.of_forall fun p => hcomp p
    _ = Measure.map h (Measure.map Prod.fst μPair) := by
          rw [Measure.map_map h_meas measurable_fst]
    _ = Measure.map h μT := by rw [hfst_eq]

end BrownianMap

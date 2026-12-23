/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Probability.Uniform
public import BGW.MetricMeasure.MeasuredScaling
public import BGW.RandomMaps.LabelledMobile
public import BGW.RandomMaps.MapComputation

/-!
# Rooted quadrangulations as random measured metric spaces

A rooted map with `m` edges is an isomorphism class of connected bipartite planar rotation systems
with a distinguished dart (`BGW.RandomMaps.OrientedRootedBipartiteMap`). `mapSpace` is its vertex
set with the graph distance and the uniform probability measure, up to measured isometry; the root
is forgotten. A rooted quadrangulation with `n` faces has `2 n` edges and all its faces of degree
`4`.
-/

@[expose] public section

open MeasureTheory BGW BGW.MetricMeasure BGW.RandomMaps
open scoped OrientedRootedBipartiteMap

namespace BrownianMap

/-- A dart exists in every rotation system, by Euler's formula. -/
private theorem exists_dart {m : ℕ} (R : BDGJSRotationSystem m) : Nonempty (Fin (2 * m)) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hv : IsEmpty (OrbitClass R.vertex) := ⟨fun q => Quotient.inductionOn q fun d => h.elim d⟩
  have hf : IsEmpty (OrbitClass (R.edge.trans R.vertex)) :=
    ⟨fun q => Quotient.inductionOn q fun d => h.elim d⟩
  have h₁ := R.genus_zero
  rw [@Nat.card_of_isEmpty _ hv, @Nat.card_of_isEmpty _ hf] at h₁
  omega

/-- The graph of a map is connected. -/
theorem connected_mapSimpleGraph {m : ℕ} (R : BDGJSRotationSystem m) :
    (mapSimpleGraph R).Connected := by
  obtain ⟨d₀⟩ := exists_dart R
  have hadj : ∀ d, (mapSimpleGraph R).Reachable (orbit R.vertex d) (orbit R.vertex (R.edge d)) :=
    fun d => ((mapSimpleGraph_adj R _ _).2 ⟨d, rfl, rfl⟩).reachable
  have hrot : ∀ d, orbit R.vertex (R.vertex d) = orbit R.vertex d := fun d =>
    Quotient.sound (show R.vertex.SameCycle (R.vertex d) d from ⟨-1, by simp⟩)
  have hstep : ∀ g : Equiv.Perm (Fin (2 * m)),
      g = R.edge ∨ g = R.edge.symm ∨ g = R.vertex ∨ g = R.vertex.symm →
      ∀ d, (mapSimpleGraph R).Reachable (orbit R.vertex d) (orbit R.vertex (g d)) := by
    rintro g (rfl | rfl | rfl | rfl) d
    · exact hadj d
    · simpa using (hadj (R.edge.symm d)).symm
    · rw [hrot]
    · have h := hrot (R.vertex.symm d)
      rw [Equiv.apply_symm_apply] at h
      rw [h]
  have hword : ∀ gs : List (Equiv.Perm (Fin (2 * m))),
      (∀ g ∈ gs, g = R.edge ∨ g = R.edge.symm ∨ g = R.vertex ∨ g = R.vertex.symm) →
      ∀ d, (mapSimpleGraph R).Reachable (orbit R.vertex d)
        (orbit R.vertex (gs.foldl (fun x g => g x) d)) := by
    intro gs
    induction gs with
    | nil => exact fun _ _ => .rfl
    | cons g gs ih =>
      intro h d
      exact (hstep g (h g List.mem_cons_self) d).trans
        (ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) (g d))
  refine { nonempty := ⟨orbit R.vertex d₀⟩, preconnected := fun v w => ?_ }
  induction v using Quotient.inductionOn with
  | _ d =>
    induction w using Quotient.inductionOn with
    | _ d' =>
      obtain ⟨gs, hgs, rfl⟩ := R.connected d d'
      exact hword gs hgs d

/-- The vertices of a map, a type of its own that carries the graph distance. -/
@[ext]
structure MapVertex {m : ℕ} (R : BDGJSRotationSystem m) where
  /-- The vertex, as an orbit of darts. -/
  vertex : OrbitClass R.vertex

namespace MapVertex

variable {m : ℕ} (R : BDGJSRotationSystem m)

instance instFinite : Finite (MapVertex R) :=
  Finite.of_injective (fun v : MapVertex R => v.vertex) fun _ _ h => MapVertex.ext h

instance instNonempty : Nonempty (MapVertex R) := ⟨⟨(connected_mapSimpleGraph R).nonempty.some⟩⟩

/-- The graph distance on the vertices of a map. -/
noncomputable instance instMetricSpace : MetricSpace (MapVertex R) where
  dist u v := (mapSimpleGraph R).dist u.vertex v.vertex
  dist_self u := by simp
  dist_comm u v := by rw [SimpleGraph.dist_comm]
  dist_triangle u v w := mod_cast (connected_mapSimpleGraph R).dist_triangle
  eq_of_dist_eq_zero {u v} h :=
    MapVertex.ext ((connected_mapSimpleGraph R).dist_eq_zero_iff.1 (Nat.cast_eq_zero.1 h))

theorem dist_eq (u v : MapVertex R) :
    dist u v = ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ) := rfl

noncomputable instance instMeasurableSpace : MeasurableSpace (MapVertex R) := borel _

instance instBorelSpace : BorelSpace (MapVertex R) := ⟨rfl⟩

end MapVertex

/-- The vertices of a map with the graph distance and the uniform probability measure. -/
noncomputable def rotationSpace {m : ℕ} (R : BDGJSRotationSystem m) : CompactMeasuredSpace.{0} :=
  CompactMeasuredSpace.of (MapVertex R) (uniformLaw (MapVertex R))

private theorem sameCycle_map {D : Type*} {f g : Equiv.Perm D} (e : D ≃ D)
    (h : ∀ d, e (f d) = g (e d)) {a b : D} (hab : f.SameCycle a b) : g.SameCycle (e a) (e b) := by
  obtain ⟨i, rfl⟩ := hab
  refine ⟨i, ?_⟩
  have hc : ∀ i : ℤ, (g ^ i) (e a) = e ((f ^ i) a) := by
    have : g = e.permCongr f := by
      ext d
      simp [h]
    intro i
    rw [this, ← Equiv.permCongrHom_coe, ← map_zpow]
    simp
  exact hc i

private def orbitCongr {D : Type*} {f g : Equiv.Perm D} (e : D ≃ D) (h : ∀ d, e (f d) = g (e d)) :
    OrbitClass f ≃ OrbitClass g :=
  Quotient.congr e fun a b => ⟨sameCycle_map e h, fun hab => by
    have hab' := sameCycle_map e.symm (f := g) (g := f) (fun d => e.injective (by simp [h])) hab
    rwa [e.symm_apply_apply, e.symm_apply_apply] at hab'⟩

private theorem dist_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hH : H.Connected) (f : G ≃g H) (u v : V) : H.dist (f u) (f v) = G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hH.exists_walk_length_eq_dist (f u) (f v)
  refine le_antisymm ?_ ?_
  · simpa [hp] using H.dist_le (p.map f.toHom)
  · simpa [hq] using G.dist_le (q.map f.symm.toHom)

/-- The measured metric space of a map is invariant under relabelling of the darts. -/
theorem toMeasuredGHSpace_rotationSpace_congr {m : ℕ} {R S : BDGJSRotationSystem m}
    (e : Fin (2 * m) ≃ Fin (2 * m)) (hedge : ∀ d, e (R.edge d) = S.edge (e d))
    (hvertex : ∀ d, e (R.vertex d) = S.vertex (e d)) :
    toMeasuredGHSpace (rotationSpace R) = toMeasuredGHSpace (rotationSpace S) := by
  let E : OrbitClass R.vertex ≃ OrbitClass S.vertex := orbitCongr e hvertex
  have hE : ∀ d, E (orbit R.vertex d) = orbit S.vertex (e d) := fun _ => rfl
  have hadj : ∀ {v w}, (mapSimpleGraph S).Adj (E v) (E w) ↔ (mapSimpleGraph R).Adj v w := by
    intro v w
    rw [mapSimpleGraph_adj, mapSimpleGraph_adj]
    constructor
    · rintro ⟨d, hv, hw⟩
      refine ⟨e.symm d, E.injective ?_, E.injective ?_⟩
      · rw [hE, e.apply_symm_apply, hv]
      · rw [hE, hedge, e.apply_symm_apply, hw]
    · rintro ⟨d, rfl, rfl⟩
      exact ⟨e d, hE d, by rw [hE, hedge]⟩
  let F : mapSimpleGraph R ≃g mapSimpleGraph S := ⟨E, hadj⟩
  let iso : MapVertex R ≃ᵢ MapVertex S :=
    { toFun := fun v => ⟨E v.vertex⟩
      invFun := fun v => ⟨E.symm v.vertex⟩
      left_inv := fun v => MapVertex.ext (E.symm_apply_apply _)
      right_inv := fun v => MapVertex.ext (E.apply_symm_apply _)
      isometry_toFun := Isometry.of_dist_eq fun u v => by
        rw [MapVertex.dist_eq, MapVertex.dist_eq]
        exact congrArg _
          (dist_iso (connected_mapSimpleGraph R) (connected_mapSimpleGraph S) F _ _) }
  rw [MeasuredGHSpace.toMeasuredGHSpace_eq_iff]
  exact ⟨iso, congrArg Subtype.val
    (uniformLaw_map_equiv iso.toEquiv iso.continuous.measurable)⟩

/-- The measured metric space of a rooted map: its vertices, the graph distance and the uniform
probability measure, up to measured isometry. The root is forgotten. -/
noncomputable def mapSpace {m : ℕ} (M : OrientedRootedBipartiteMap m) : MeasuredGHSpace.{0} :=
  OrientedRootedBipartiteMap.elim (fun R => toMeasuredGHSpace (rotationSpace R.rotation))
    (fun _ _ h => by
      obtain ⟨e, hedge, hvertex, -⟩ := OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.1 h
      exact toMeasuredGHSpace_rotationSpace_congr e hedge hvertex) M

@[simp] theorem mapSpace_ofRaw {m : ℕ} (R : RawOrientedRootedMap m) :
    mapSpace (OrientedRootedBipartiteMap.ofRaw R) = toMeasuredGHSpace (rotationSpace R.rotation) :=
  OrientedRootedBipartiteMap.elim_ofRaw _ _ R

/-- Every face of the rotation system has degree `4`. -/
def FacesHaveDegreeFour {m : ℕ} (R : BDGJSRotationSystem m) : Prop :=
  ∀ f : OrbitClass (facePerm R), faceDegree f = 4

/-- Rooted quadrangulations of the sphere with `n` faces: rooted maps with `2 n` edges whose faces
all have degree `4`. They have `n + 2` vertices, and multiple edges are allowed. -/
def RootedQuadrangulation (n : ℕ) :=
  {M : OrientedRootedBipartiteMap (2 * n) //
    ∃ R, OrientedRootedBipartiteMap.ofRaw R = M ∧ FacesHaveDegreeFour R.rotation}

instance RootedQuadrangulation.instFinite (n : ℕ) :
    Finite (RootedQuadrangulation n) := Subtype.finite

instance RootedQuadrangulation.instMeasurableSpace (n : ℕ) :
    MeasurableSpace (RootedQuadrangulation n) := ⊤

/-- Rooted quadrangulations of the sphere with `n` faces and a distinguished vertex. -/
def RootedPointedQuadrangulation (n : ℕ) :=
  {M : OrientedRootedPointedBipartiteMap (2 * n) //
    ∃ R, OrientedRootedPointedBipartiteMap.ofRaw R = M ∧ FacesHaveDegreeFour R.rotation}

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Rooted
public import BrownianMap.Quadrangulations.MobileQuadrangulation

/-!
# Pointings of a rooted quadrangulation

Different pointings of a rooted map give different rooted pointed maps, and a rooted
quadrangulation with `n` faces has `n + 2` vertices.
-/

@[expose] public section

open BGW BGW.RandomMaps

namespace BrownianMap

/-- A bijection of the darts of a map that commutes with the two permutations and fixes a dart is
the identity. -/
theorem eq_refl_of_comm_of_fixed {m : ℕ} (R : BDGJSRotationSystem m)
    (e : Equiv.Perm (Fin (2 * m)))
    (hα : ∀ d, e (R.edge d) = R.edge (e d))
    (hσ : ∀ d, e (R.vertex d) = R.vertex (e d))
    {d₀ : Fin (2 * m)} (h₀ : e d₀ = d₀) : e = Equiv.refl _ := by
  have hα_symm : ∀ d, e (R.edge.symm d) = R.edge.symm (e d) := by
    intro d
    apply R.edge.injective
    rw [← hα (R.edge.symm d), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hσ_symm : ∀ d, e (R.vertex.symm d) = R.vertex.symm (e d) := by
    intro d
    apply R.vertex.injective
    rw [← hσ (R.vertex.symm d), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hstep : ∀ (g : Equiv.Perm (Fin (2 * m))) (x : Fin (2 * m)), e x = x →
      (g = R.edge ∨ g = R.edge.symm ∨ g = R.vertex ∨ g = R.vertex.symm) →
      e (g x) = g x := by
    rintro g x hx (rfl | rfl | rfl | rfl)
    · rw [hα x, hx]
    · rw [hα_symm x, hx]
    · rw [hσ x, hx]
    · rw [hσ_symm x, hx]
  have hword : ∀ (gs : List (Equiv.Perm (Fin (2 * m)))),
      (∀ g ∈ gs, g = R.edge ∨ g = R.edge.symm ∨ g = R.vertex ∨ g = R.vertex.symm) →
      ∀ x, e x = x → e (gs.foldl (fun y g => g y) x) = gs.foldl (fun y g => g y) x := by
    intro gs
    induction gs with
    | nil => intro _ x hx; exact hx
    | cons g gs ih =>
      intro hgs x hx
      exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
        (g x) (hstep g x hx (hgs g List.mem_cons_self))
  apply Equiv.ext
  intro d
  obtain ⟨gs, hgs, hfold⟩ := R.connected d₀ d
  have hd := hword gs hgs d₀ h₀
  rw [hfold] at hd
  exact hd

/-- Pointing a rooted map at different vertices gives different rooted pointed maps. -/
theorem injective_pointing {m : ℕ} (R : RawOrientedRootedMap m) :
    Function.Injective fun p : OrbitClass R.rotation.vertex =>
      OrientedRootedPointedBipartiteMap.ofRaw ⟨R.rotation, R.rootDart, p⟩ := by
  intro p q hpq
  obtain ⟨d, hd⟩ := Quotient.exists_rep p
  rw [← hd] at hpq ⊢
  rw [OrientedRootedPointedBipartiteMap.ofRaw_eq_iff] at hpq
  obtain ⟨e, hα, hσ, hroot, hpoint⟩ :=
    OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff.mp hpq
  have he : e = Equiv.refl _ :=
    eq_refl_of_comm_of_fixed R.rotation e hα hσ hroot
  have hpointd : orbit R.rotation.vertex (e d) = q := hpoint (d := d) rfl
  rw [he] at hpointd
  exact hpointd

/-- A rooted quadrangulation with `n` faces has `n + 2` vertices, and pointing it at different
vertices gives different rooted pointed maps. -/
theorem card_vertex_and_injective {n : ℕ} (R : RawOrientedRootedMap (2 * n))
    (hR : FacesHaveDegreeFour R.rotation) :
    Nat.card (OrbitClass R.rotation.vertex) = n + 2 ∧
      Function.Injective fun p : OrbitClass R.rotation.vertex =>
        OrientedRootedPointedBipartiteMap.ofRaw ⟨R.rotation, R.rootDart, p⟩ :=
  ⟨card_orbitClass_vertex_of_faceDegree R.rotation hR, injective_pointing R⟩

end BrownianMap

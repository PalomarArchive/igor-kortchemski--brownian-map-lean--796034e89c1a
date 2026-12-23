/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Rooted

/-!
# Rooted quadrangulations exist

For every `n ≥ 1` there is a rooted quadrangulation with `n` faces: the image under the
Bouttier--Di Francesco--Guitter bijection of a comb with `n` internal vertices of outdegree `2` and
constant labels. The uniform law on rooted quadrangulations with `n` faces, and the law of the
rescaled measured metric space of such a random quadrangulation, are therefore defined.
-/

@[expose] public section

open MeasureTheory BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps

namespace BrownianMap

/-- The comb with `k` internal vertices, all of outdegree `2`. -/
private def comb : ℕ → PlaneTree
  | 0 => leaf
  | k + 1 => node [comb k, leaf]

private theorem size_comb (k : ℕ) : (comb k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl : leaf.size = 1 := rfl
    rw [comb, size_node]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ih, hl]
    omega

private theorem degreeCount_comb (k : ℕ) : (comb k).degreeCount 0 = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [degreeCount] at ih ⊢
    rw [comb, degrees_node]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.length_cons,
      List.length_nil, List.count_cons, List.count_append, ih, show leaf.degrees = [0] from rfl]
    simp

private theorem rootDegree_fringe_comb (k : ℕ) (u : List ℕ) (s : PlaneTree)
    (h : (comb k).fringe? u = some s) : s.rootDegree = 0 ∨ s.rootDegree = 2 := by
  have hleaf : ∀ (u : List ℕ) (s : PlaneTree), leaf.fringe? u = some s → s.rootDegree = 0 := by
    rintro (_ | ⟨i, u⟩) s h
    · obtain rfl : leaf = s := by simpa using h
      rfl
    · simp [fringe?_cons, leaf] at h
  induction k generalizing u with
  | zero => exact .inl (hleaf u s h)
  | succ k ih =>
    rcases u with _ | ⟨i, u⟩
    · obtain rfl : comb (k + 1) = s := by simpa using h
      exact .inr rfl
    · rw [comb, fringe?_cons] at h
      rcases i with _ | _ | i
      · exact ih u (by simpa using h)
      · exact .inl (hleaf u s (by simpa using h))
      · simp at h

/-- The comb with all labels equal to zero, as a mobile. -/
private def combMobile (n : ℕ) : LabelledMobileCell (2 * n + 1) (n + 1) :=
  ⟨{ tree := comb n
     label := fun _ => 0
     label_root := rfl
     label_first := by intros; norm_num
     label_step := by intros; norm_num
     label_last := by intros; rfl }, size_comb n, degreeCount_comb n⟩

theorem nonempty_rootedQuadrangulation (n : ℕ) (hn : 0 < n) :
    Nonempty (RootedQuadrangulation n) := by
  have hn' : 2 ≤ 2 * n + 1 := by omega
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective
    (bdgjsMap hn' (combMobile n) true).1
  obtain ⟨E, _, hE, _⟩ := bdgjs_faceDegree hn' (combMobile n) true R hR
  refine ⟨⟨OrientedRootedBipartiteMap.ofRaw ⟨R.rotation, R.rootDart⟩, ⟨R.rotation, R.rootDart⟩, rfl,
    fun f => ?_⟩⟩
  obtain ⟨u, rfl⟩ := E.surjective f
  have h := rootDegree_fringe_comb n u.1.1 _ (fringe_subtree u.1)
  have h' := u.2
  rw [outdegree_eq_rootDegree] at h'
  rw [hE, outdegree_eq_rootDegree]
  omega

instance RootedQuadrangulation.instNonempty (n : ℕ) [hn : NeZero n] :
    Nonempty (RootedQuadrangulation n) :=
  nonempty_rootedQuadrangulation n (Nat.pos_of_ne_zero hn.out)

/-- The scale `(9 / (8 n))^{1/4}` of distances in a quadrangulation with `n` faces. -/
noncomputable def distanceScale (n : ℕ) : ℝ := (9 / (8 * n)) ^ (1 / 4 : ℝ)

theorem distanceScale_pos (n : ℕ) [NeZero n] : 0 < distanceScale n := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold distanceScale
  positivity

/-- The law of the vertex set of a uniform rooted quadrangulation with `n` faces, with the graph
distance multiplied by `(9 / (8 n))^{1/4}` and the uniform probability measure. -/
noncomputable def quadrangulationSpaceLaw (n : ℕ) [NeZero n] :
    ProbabilityMeasure MeasuredGHSpace.{0} :=
  (uniformLaw (RootedQuadrangulation n)).map fun M =>
    MeasuredGHSpace.scale (distanceScale n) (distanceScale_pos n) (mapSpace M.1)

end BrownianMap

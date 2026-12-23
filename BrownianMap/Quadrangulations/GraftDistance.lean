/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.BlockRemoval
public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.GraftContour
public import BrownianMap.Quadrangulations.TreeContour

/-!
# Distances in a tree and in the tree with a grafted part

We compare the distances between the corners of a tree with the distances between the same corners
in the tree obtained by grafting another tree at one of its corners.
-/

@[expose] public section

namespace BrownianMap

namespace IncrementTree

private theorem isLabelledContour_cornerVertex_vertexLabel (T : IncrementTree) :
    IsLabelledContour (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel := by
  have hsize : 2 * (T.plane.size - 1) = 2 * T.numNodes := by
    rw [size_plane]
    omega
  rw [← hsize]
  exact isLabelledContour_cornerVertex T.plane fun u i h => by
    simpa only [vertexLabel] using abs_labelAt_sub_le T 0 u i h

private theorem isCyclicCornerGraph_cornerGraph_vertexLabel (T : IncrementTree) :
    IsCyclicCornerGraph (cornerVertex T.plane) (2 * T.numNodes)
      T.vertexLabel (cornerGraph T.plane T.vertexLabel) := by
  have hsize : 2 * (T.plane.size - 1) = 2 * T.numNodes := by
    rw [size_plane]
    omega
  rw [← hsize]
  exact (isCyclicCornerGraph_cornerVertex_iff (t := T.plane) (ℓ := T.vertexLabel)
    (G := cornerGraph T.plane T.vertexLabel)).mpr
    (isCornerGraph_cornerGraph T.plane T.vertexLabel)

private theorem getD_contourHeights_zero (J : IncrementTree) :
    (J.contourHeights 0).getD 0 0 = 0 := by
  cases J <;> simp [contourHeights]

private theorem getD_contourHeights_last (J : IncrementTree) :
    (J.contourHeights 0).getD (2 * J.numNodes) 0 = 0 :=
  (isDistanceTable J).height_last

private theorem skipBlock_mono {a M i j : ℕ} (h : i ≤ j) :
    skipBlock a M i ≤ skipBlock a M j := by
  unfold skipBlock
  by_cases hi : i ≤ a <;> by_cases hj : j ≤ a
  · simp [hi, hj, h]
  · simp [hi, hj]
    omega
  · omega
  · simp [hi, hj]
    omega

private theorem skipBlock_le_graft {a N M k : ℕ} (hk : k ≤ N) :
    skipBlock a M k ≤ N + M := by
  unfold skipBlock
  by_cases h : k ≤ a <;> simp [h] <;> omega

private theorem getD_contourHeights_graft_at_p (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    ((graft T p J).contourHeights 0).getD p 0 = (T.contourHeights 0).getD p 0 := by
  have hle : p ≤ 2 * (T.numNodes + J.numNodes) := by omega
  rw [getD_contourHeights_graft T J hp hle]
  rw [ite_eq_right (by omega : ¬ p < p), ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)]
  have hsub : p - p = 0 := by omega
  rw [hsub, getD_contourHeights_zero J, Nat.add_zero]

private theorem getD_contourHeights_graft_at_p_add (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    ((graft T p J).contourHeights 0).getD (p + 2 * J.numNodes) 0 =
      (T.contourHeights 0).getD p 0 := by
  have hle : p + 2 * J.numNodes ≤ 2 * (T.numNodes + J.numNodes) := by omega
  rw [getD_contourHeights_graft T J hp hle]
  rw [ite_eq_right (by omega : ¬ p + 2 * J.numNodes < p),
    ite_eq_left (by omega : p + 2 * J.numNodes ≤ p + 2 * J.numNodes)]
  have hsub : p + 2 * J.numNodes - p = 2 * J.numNodes := by omega
  rw [hsub, getD_contourHeights_last J, Nat.add_zero]

private theorem getD_contourHeights_graft_skipBlock (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) {k : ℕ} (hk : k ≤ 2 * T.numNodes) :
    ((graft T p J).contourHeights 0).getD (skipBlock p (2 * J.numNodes) k) 0 =
      (T.contourHeights 0).getD k 0 := by
  have hkb : skipBlock p (2 * J.numNodes) k ≤ 2 * (T.numNodes + J.numNodes) := by
    have := skipBlock_le_graft (a := p) (N := 2 * T.numNodes) (M := 2 * J.numNodes) hk
    omega
  rw [getD_contourHeights_graft T J hp hkb]
  by_cases hkp : k ≤ p
  · have hs : skipBlock p (2 * J.numNodes) k = k := by simp [skipBlock, hkp]
    rw [hs]
    by_cases hlt : k < p
    · rw [ite_eq_left hlt]
    · have hkeq : k = p := by omega
      rw [hkeq, ite_eq_right (by omega : ¬ p < p), ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)]
      have hsub : p - p = 0 := by omega
      rw [hsub, getD_contourHeights_zero J, Nat.add_zero]
  · have hgt : p < k := by omega
    have hs : skipBlock p (2 * J.numNodes) k = k + 2 * J.numNodes := by
      simp [skipBlock, hkp]
    rw [hs]
    rw [ite_eq_right (by omega : ¬ k + 2 * J.numNodes < p),
      ite_eq_right (by omega : ¬ k + 2 * J.numNodes ≤ p + 2 * J.numNodes)]
    have hsub : k + 2 * J.numNodes - 2 * J.numNodes = k := by omega
    rw [hsub]

/-- The first and the last corner of the grafted tree are corners of the same vertex. -/
theorem cornerVertex_graft_left (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    cornerVertex (graft T p J).plane p =
      cornerVertex (graft T p J).plane (p + 2 * J.numNodes) := by
  have hnum : 2 * (graft T p J).numNodes = 2 * T.numNodes + 2 * J.numNodes := by
    rw [numNodes_graft]
    omega
  have hle : p + 2 * J.numNodes ≤ 2 * (graft T p J).numNodes := by
    rw [hnum]
    omega
  rw [cornerVertex_eq_iff (graft T p J) (by omega) hle]
  constructor
  · rw [getD_contourHeights_graft_at_p T J hp,
      getD_contourHeights_graft_at_p_add T J hp]
  · intro k hk1 hk2
    rw [getD_contourHeights_graft_at_p T J hp]
    have hkb : k ≤ 2 * (T.numNodes + J.numNodes) := by omega
    rw [getD_contourHeights_graft T J hp hkb]
    rw [ite_eq_right (by omega : ¬ k < p), ite_eq_left (by omega : k ≤ p + 2 * J.numNodes)]
    exact Nat.le_add_right _ _

private theorem cornerVertex_graft_skipBlock_iff_of_le (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * T.numNodes) :
    cornerVertex T.plane i = cornerVertex T.plane j ↔
      cornerVertex (graft T p J).plane (skipBlock p (2 * J.numNodes) i) =
        cornerVertex (graft T p J).plane (skipBlock p (2 * J.numNodes) j) := by
  have hi : i ≤ 2 * T.numNodes := le_trans hij hj
  have hnum : 2 * (graft T p J).numNodes = 2 * T.numNodes + 2 * J.numNodes := by
    rw [numNodes_graft]
    omega
  have hsi_le : skipBlock p (2 * J.numNodes) i ≤ skipBlock p (2 * J.numNodes) j :=
    skipBlock_mono hij
  have hsj_le : skipBlock p (2 * J.numNodes) j ≤ 2 * (T.numNodes + J.numNodes) := by
    have := skipBlock_le_graft (a := p) (N := 2 * T.numNodes) (M := 2 * J.numNodes) hj
    omega
  have hsj_graft : skipBlock p (2 * J.numNodes) j ≤ 2 * (graft T p J).numNodes := by
    rw [hnum]
    omega
  have hHi := getD_contourHeights_graft_skipBlock T J hp hi
  have hHj := getD_contourHeights_graft_skipBlock T J hp hj
  rw [cornerVertex_eq_iff T hij hj,
    cornerVertex_eq_iff (graft T p J) hsi_le hsj_graft]
  constructor
  · rintro ⟨heq, hmin⟩
    constructor
    · rw [hHi, hHj, heq]
    · intro x hx1 hx2
      have hxb : x ≤ 2 * (T.numNodes + J.numNodes) := by omega
      rw [hHi]
      by_cases hxlt : x < p
      · have hxg : ((graft T p J).contourHeights 0).getD x 0 =
            (T.contourHeights 0).getD x 0 := by
          rw [getD_contourHeights_graft T J hp hxb, ite_eq_left hxlt]
        rw [hxg]
        have hix : i ≤ x := by
          by_cases hip : i ≤ p
          · have hsi : skipBlock p (2 * J.numNodes) i = i := by simp [skipBlock, hip]
            omega
          · have hsi : skipBlock p (2 * J.numNodes) i = i + 2 * J.numNodes := by
              simp [skipBlock, hip]
            omega
        have hxj : x ≤ j := by
          by_cases hjp : j ≤ p
          · have hsj : skipBlock p (2 * J.numNodes) j = j := by simp [skipBlock, hjp]
            omega
          · omega
        exact hmin x hix hxj
      · by_cases hxle : x ≤ p + 2 * J.numNodes
        · have hxg : ((graft T p J).contourHeights 0).getD x 0 =
              (T.contourHeights 0).getD p 0 +
                (J.contourHeights 0).getD (x - p) 0 := by
            rw [getD_contourHeights_graft T J hp hxb, ite_eq_right hxlt, ite_eq_left hxle]
          rw [hxg]
          have hip : i ≤ p := by
            by_contra hcon
            have hsi : skipBlock p (2 * J.numNodes) i = i + 2 * J.numNodes := by
              simp [skipBlock, hcon]
            omega
          have hpj : p ≤ j := by
            by_contra hcon
            have hjp : j ≤ p := by omega
            have hsj : skipBlock p (2 * J.numNodes) j = j := by simp [skipBlock, hjp]
            omega
          have hle := hmin p hip hpj
          omega
        · have hxg : ((graft T p J).contourHeights 0).getD x 0 =
              (T.contourHeights 0).getD (x - 2 * J.numNodes) 0 := by
            rw [getD_contourHeights_graft T J hp hxb, ite_eq_right hxlt, ite_eq_right hxle]
          rw [hxg]
          have hki : i ≤ x - 2 * J.numNodes := by
            by_cases hip : i ≤ p
            · have hsi : skipBlock p (2 * J.numNodes) i = i := by simp [skipBlock, hip]
              omega
            · have hsi : skipBlock p (2 * J.numNodes) i = i + 2 * J.numNodes := by
                simp [skipBlock, hip]
              omega
          have hkj : x - 2 * J.numNodes ≤ j := by
            by_cases hjp : j ≤ p
            · have hsj : skipBlock p (2 * J.numNodes) j = j := by simp [skipBlock, hjp]
              omega
            · have hsj : skipBlock p (2 * J.numNodes) j = j + 2 * J.numNodes := by
                simp [skipBlock, hjp]
              omega
          exact hmin (x - 2 * J.numNodes) hki hkj
  · rintro ⟨heq, hmin⟩
    constructor
    · rw [← hHi, ← hHj, heq]
    · intro k hik hkj
      rw [← hHi]
      have hsk1 : skipBlock p (2 * J.numNodes) i ≤ skipBlock p (2 * J.numNodes) k :=
        skipBlock_mono hik
      have hsk2 : skipBlock p (2 * J.numNodes) k ≤ skipBlock p (2 * J.numNodes) j :=
        skipBlock_mono hkj
      have hsk := hmin (skipBlock p (2 * J.numNodes) k) hsk1 hsk2
      have hk' : k ≤ 2 * T.numNodes := le_trans hkj hj
      rwa [getD_contourHeights_graft_skipBlock T J hp hk'] at hsk

private theorem cornerVertex_graft_skipBlock_iff (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) {i j : ℕ} (hi : i ≤ 2 * T.numNodes)
    (hj : j ≤ 2 * T.numNodes) :
    cornerVertex T.plane i = cornerVertex T.plane j ↔
      cornerVertex (graft T p J).plane (skipBlock p (2 * J.numNodes) i) =
        cornerVertex (graft T p J).plane (skipBlock p (2 * J.numNodes) j) := by
  by_cases hij : i ≤ j
  · exact cornerVertex_graft_skipBlock_iff_of_le T J hp hij hj
  · have hji : j ≤ i := by omega
    have hle := cornerVertex_graft_skipBlock_iff_of_le T J hp (i := j) (j := i) hji hi
    constructor
    · intro h
      exact (hle.mp h.symm).symm
    · intro h
      exact (hle.mpr h.symm).symm

private theorem vertexLabel_graft_skipBlock (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) {k : ℕ} (hk : k ≤ 2 * T.numNodes) :
    T.vertexLabel (cornerVertex T.plane k) =
      (graft T p J).vertexLabel
        (cornerVertex (graft T p J).plane (skipBlock p (2 * J.numNodes) k)) := by
  rw [vertexLabel_cornerVertex T k, vertexLabel_cornerVertex (graft T p J)]
  have hkb : skipBlock p (2 * J.numNodes) k ≤ 2 * (T.numNodes + J.numNodes) := by
    have := skipBlock_le_graft (a := p) (N := 2 * T.numNodes) (M := 2 * J.numNodes) hk
    omega
  rw [getD_contourLabels_graft T J hp hkb]
  by_cases hkp : k ≤ p
  · have hs : skipBlock p (2 * J.numNodes) k = k := by simp [skipBlock, hkp]
    rw [hs]
    by_cases hlt : k < p
    · rw [ite_eq_left hlt]
    · have hkeq : k = p := by omega
      rw [hkeq, ite_eq_right (by omega : ¬ p < p), ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)]
      have hsub : p - p = 0 := by omega
      rw [hsub, getD_contourLabels_zero J 0 0, add_zero]
  · have hgt : p < k := by omega
    have hs : skipBlock p (2 * J.numNodes) k = k + 2 * J.numNodes := by
      simp [skipBlock, hkp]
    rw [hs, ite_eq_right (by omega : ¬ k + 2 * J.numNodes < p),
      ite_eq_right (by omega : ¬ k + 2 * J.numNodes ≤ p + 2 * J.numNodes)]
    have hsub : k + 2 * J.numNodes - 2 * J.numNodes = k := by omega
    rw [hsub]

private theorem vertexLabel_graft_at_p (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    (graft T p J).vertexLabel (cornerVertex (graft T p J).plane p) =
      (T.contourLabels 0).getD p 0 := by
  rw [vertexLabel_cornerVertex (graft T p J)]
  have hle : p ≤ 2 * (T.numNodes + J.numNodes) := by omega
  rw [getD_contourLabels_graft T J hp hle]
  rw [ite_eq_right (by omega : ¬ p < p), ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)]
  have hsub : p - p = 0 := by omega
  rw [hsub, getD_contourLabels_zero J 0 0, add_zero]

/-- **Grafting a tree does not decrease the distances** between the corners of the initial tree. -/
theorem mapDist_le_mapDist_graft (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) {i j : ℕ} (hi : i ≤ 2 * T.numNodes)
    (hj : j ≤ 2 * T.numNodes) :
    T.mapDist i j ≤ (graft T p J).mapDist
      (skipBlock p (2 * J.numNodes) i) (skipBlock p (2 * J.numNodes) j) := by
  have hnum : 2 * (graft T p J).numNodes = 2 * T.numNodes + 2 * J.numNodes := by
    rw [numNodes_graft]
    omega
  have h := IsCyclicCornerGraph.dist_le_dist_skipBlock
    (c := cornerVertex (graft T p J).plane) (c₀ := cornerVertex T.plane)
    (N := 2 * T.numNodes) (M := 2 * J.numNodes) (a := p)
    (ℓ := (graft T p J).vertexLabel) (ℓ₀ := T.vertexLabel)
    (G := cornerGraph (graft T p J).plane (graft T p J).vertexLabel)
    (G₀ := cornerGraph T.plane T.vertexLabel)
    (by
      rw [← hnum]
      exact isLabelledContour_cornerVertex_vertexLabel (graft T p J))
    (isLabelledContour_cornerVertex_vertexLabel T)
    (by
      rw [← hnum]
      exact isCyclicCornerGraph_cornerGraph_vertexLabel (graft T p J))
    (isCyclicCornerGraph_cornerGraph_vertexLabel T)
    hp
    (cornerVertex_graft_left T J hp)
    (fun i hi j hj => cornerVertex_graft_skipBlock_iff T J hp hi hj)
    (fun i hi => vertexLabel_graft_skipBlock T J hp hi)
    hi hj
  simpa only [mapDist] using h

/-- **Grafting a tree does not change the distances that are reached above the label of the
vertex where it is grafted.** -/
theorem mapDist_graft_le (T J : IncrementTree) {p : ℕ} (hp : p ≤ 2 * T.numNodes)
    {i j : ℕ} (hi : i ≤ 2 * T.numNodes) (hj : j ≤ 2 * T.numNodes)
    (hlow : 2 * (T.contourLabels 0).getD p 0 ≤
      (T.contourLabels 0).getD i 0 + (T.contourLabels 0).getD j 0 - T.mapDist i j) :
    (graft T p J).mapDist (skipBlock p (2 * J.numNodes) i)
      (skipBlock p (2 * J.numNodes) j) ≤ T.mapDist i j := by
  have hnum : 2 * (graft T p J).numNodes = 2 * T.numNodes + 2 * J.numNodes := by
    rw [numNodes_graft]
    omega
  have hlow' : 2 * (graft T p J).vertexLabel
      (cornerVertex (graft T p J).plane p) ≤
      T.vertexLabel (cornerVertex T.plane i) + T.vertexLabel (cornerVertex T.plane j) -
        (cornerGraph T.plane T.vertexLabel).dist
          (some (cornerVertex T.plane i)) (some (cornerVertex T.plane j)) := by
    rw [vertexLabel_graft_at_p T J hp, vertexLabel_cornerVertex T i,
      vertexLabel_cornerVertex T j]
    simpa only [mapDist] using hlow
  have h := IsCyclicCornerGraph.dist_skipBlock_le_dist
    (c := cornerVertex (graft T p J).plane) (c₀ := cornerVertex T.plane)
    (N := 2 * T.numNodes) (M := 2 * J.numNodes) (a := p)
    (ℓ := (graft T p J).vertexLabel) (ℓ₀ := T.vertexLabel)
    (G := cornerGraph (graft T p J).plane (graft T p J).vertexLabel)
    (G₀ := cornerGraph T.plane T.vertexLabel)
    (by
      rw [← hnum]
      exact isLabelledContour_cornerVertex_vertexLabel (graft T p J))
    (isLabelledContour_cornerVertex_vertexLabel T)
    (by
      rw [← hnum]
      exact isCyclicCornerGraph_cornerGraph_vertexLabel (graft T p J))
    (isCyclicCornerGraph_cornerGraph_vertexLabel T)
    hp
    (cornerVertex_graft_left T J hp)
    (fun i hi j hj => cornerVertex_graft_skipBlock_iff T J hp hi hj)
    (fun i hi => vertexLabel_graft_skipBlock T J hp hi)
    hi hj hlow'
  simpa only [mapDist] using h

end IncrementTree

end BrownianMap

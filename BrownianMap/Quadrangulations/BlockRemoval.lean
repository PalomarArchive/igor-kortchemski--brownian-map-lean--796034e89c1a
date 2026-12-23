/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CutGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Removing a block of a labelled contour

This module compares the graph drawn from the corners of a labelled contour with the graph drawn
from the corners of the contour obtained by removing a block between two visits of the same
vertex. It proves that removing the block does not increase the distances, and that it does not
change the short distances.
-/

@[expose] public section

namespace BrownianMap

open Classical

variable {V V₀ : Type*} {c : ℕ → V} {c₀ : ℕ → V₀} {N M a : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
  {G : SimpleGraph (Option V)} {G₀ : SimpleGraph (Option V₀)}

/-- The position in a contour of the position `i` of the contour without the `M` steps that
follow the position `a`. -/
def skipBlock (a M i : ℕ) : ℕ := if i ≤ a then i else i + M

private lemma skipBlock_of_le {a M i : ℕ} (h : i ≤ a) : skipBlock a M i = i := by
  simp [skipBlock, h]

private lemma skipBlock_of_gt {a M i : ℕ} (h : ¬ i ≤ a) : skipBlock a M i = i + M := by
  simp [skipBlock, h]

private lemma skipBlock_le {a M N i : ℕ} (hi : i ≤ N) :
    skipBlock a M i ≤ N + M := by
  by_cases h : i ≤ a
  · rw [skipBlock_of_le h]; omega
  · rw [skipBlock_of_gt h]; omega

private lemma skipBlock_strictMono {a M i j : ℕ} (hij : i < j) :
    skipBlock a M i < skipBlock a M j := by
  by_cases hi : i ≤ a <;> by_cases hj' : j ≤ a
  · rw [skipBlock_of_le hi, skipBlock_of_le hj']; exact hij
  · rw [skipBlock_of_le hi, skipBlock_of_gt hj']; omega
  · omega
  · rw [skipBlock_of_gt hi, skipBlock_of_gt hj']; omega

private lemma skipBlock_eq_zero {a M : ℕ} : skipBlock a M 0 = 0 := by
  rw [skipBlock_of_le (Nat.zero_le a)]

private lemma skipBlock_a {a M : ℕ} : skipBlock a M a = a := by
  rw [skipBlock_of_le le_rfl]

private lemma skipBlock_partition {a M N p : ℕ} (ha : a ≤ N) (hp : p ≤ N + M) :
    (∃ i ≤ N, p = skipBlock a M i) ∨ (a < p ∧ p ≤ a + M) := by
  by_cases h1 : p ≤ a
  · left
    refine ⟨p, by omega, ?_⟩
    exact (skipBlock_of_le h1).symm
  · by_cases h2 : p ≤ a + M
    · right; omega
    · left
      refine ⟨p - M, by omega, ?_⟩
      have hgt : a < p - M := by omega
      have hne : ¬ p - M ≤ a := by omega
      rw [skipBlock_of_gt hne]
      omega

private lemma IsLabelledContour.label_step_cyclic {c : ℕ → V} {K : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c K ℓ) {p : ℕ} (hp : p < K) :
    |ℓ (c ((p + 1) % K)) - ℓ (c p)| ≤ 1 := by
  have hstep := h.abs_sub_le p hp
  by_cases hlt : p + 1 < K
  · rwa [Nat.mod_eq_of_lt hlt]
  · have heq : p + 1 = K := by omega
    rw [heq, Nat.mod_self, ← h.last]
    simpa [heq] using hstep

private lemma IsLabelledContour.exists_eq_lt {c : ℕ → V} {K : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c K ℓ) (hK : 0 < K) (v : V) :
    ∃ p < K, c p = v := by
  obtain ⟨p, hp, rfl⟩ := h.exists_eq v
  rcases eq_or_lt_of_le hp with rfl | hlt
  · exact ⟨0, hK, by rw [← h.last]⟩
  · exact ⟨p, hlt, rfl⟩

private def cycPos (K a m : ℕ) : ℕ := (a + m) % K

private def cycOff (K a p : ℕ) : ℕ := (p + K - a) % K

private lemma cycOff_lt {K a p : ℕ} (hK : 0 < K) : cycOff K a p < K :=
  Nat.mod_lt _ hK

private lemma cycPos_lt {K a m : ℕ} (hK : 0 < K) : cycPos K a m < K :=
  Nat.mod_lt _ hK

private lemma cycOff_cycPos {K a m : ℕ} (ha : a ≤ K) (hm : m < K) :
    cycOff K a (cycPos K a m) = m := by
  unfold cycOff cycPos
  by_cases h : a + m < K
  · have h1 : (a + m) % K = a + m := Nat.mod_eq_of_lt h
    rw [h1]
    have h2 : a + m + K - a = m + K := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  · have h1 : (a + m) % K = a + m - K := by
      have hsplit : a + m = (a + m - K) + K := by omega
      calc
        (a + m) % K = ((a + m - K) + K) % K := congrArg (fun x => x % K) hsplit
        _ = a + m - K := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a + m - K < K)]
    rw [h1]
    have h2 : a + m - K + K - a = m := by omega
    rw [h2, Nat.mod_eq_of_lt hm]

private lemma cycPos_cycOff {K a p : ℕ} (ha : a ≤ K) (hp : p < K) :
    cycPos K a (cycOff K a p) = p := by
  unfold cycOff cycPos
  by_cases h : a ≤ p
  · have h1 : p + K - a = (p - a) + K := by omega
    have hmod : (p + K - a) % K = p - a := by
      calc
        (p + K - a) % K = ((p - a) + K) % K := congrArg (fun x => x % K) h1
        _ = p - a := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p - a < K)]
    rw [hmod]
    have h2 : a + (p - a) = p := by omega
    rw [h2, Nat.mod_eq_of_lt hp]
  · have h1 : p + K - a < K := by omega
    have hmod : (p + K - a) % K = p + K - a := Nat.mod_eq_of_lt h1
    rw [hmod]
    have h2 : a + (p + K - a) = p + K := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hp]

private lemma cycPos_cycOff_add {K a p k : ℕ} (ha : a ≤ K) (hp : p < K) :
    cycPos K a ((cycOff K a p + k) % K) = (p + k) % K := by
  unfold cycPos
  rw [Nat.add_mod_mod, ← add_assoc, ← Nat.mod_add_mod]
  rw [show (a + cycOff K a p) % K = p from cycPos_cycOff ha hp]

private lemma cycPos_inj {K a m m' : ℕ} (ha : a ≤ K) (hm : m < K) (hm' : m' < K)
    (h : cycPos K a m = cycPos K a m') : m = m' := by
  calc
    m = cycOff K a (cycPos K a m) := (cycOff_cycPos ha hm).symm
    _ = cycOff K a (cycPos K a m') := by rw [h]
    _ = m' := cycOff_cycPos ha hm'

private lemma cycOff_cycPos_add {K a p k : ℕ} (ha : a ≤ K) (hp : p < K) :
    cycOff K a ((p + k) % K) = (cycOff K a p + k) % K := by
  apply cycPos_inj ha (cycOff_lt (by omega)) (Nat.mod_lt _ (by omega))
  rw [cycPos_cycOff ha (Nat.mod_lt _ (by omega)), cycPos_cycOff_add ha hp]

private lemma cycPos_cycOff_add' {K a m k : ℕ} (ha : a ≤ K) (hm : m < K) :
    cycPos K a ((m + k) % K) = (cycPos K a m + k) % K := by
  have hK : 0 < K := by omega
  have hm' : cycPos K a m < K := cycPos_lt hK
  have h1 : cycOff K a ((cycPos K a m + k) % K) = (m + k) % K := by
    rw [cycOff_cycPos_add ha hm', cycOff_cycPos ha hm]
  have h2 : cycPos K a ((m + k) % K) = cycPos K a (cycOff K a ((cycPos K a m + k) % K)) := by
    rw [h1]
  rw [h2, cycPos_cycOff ha (Nat.mod_lt _ hK)]

private noncomputable def cycLabelSet (c : ℕ → V) (K : ℕ) (ℓ : V → ℤ) : Finset ℤ :=
  (Finset.range (K + 1)).image (fun p => ℓ (c p))

private lemma cycLabelSet_nonempty (c : ℕ → V) (K : ℕ) (ℓ : V → ℤ) :
    (cycLabelSet c K ℓ).Nonempty := by
  refine ⟨ℓ (c 0), ?_⟩
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K), rfl⟩

private noncomputable def minCycLabel (c : ℕ → V) (K : ℕ) (ℓ : V → ℤ) : ℤ :=
  (cycLabelSet c K ℓ).min' (cycLabelSet_nonempty c K ℓ)

private lemma minCycLabel_le {c : ℕ → V} {K : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c K ℓ) (hK : 0 < K) (v : V) :
    minCycLabel c K ℓ ≤ ℓ v := by
  obtain ⟨p, hp, rfl⟩ := h.exists_eq_lt hK v
  exact Finset.min'_le (cycLabelSet c K ℓ) (ℓ (c p))
    (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (by omega), rfl⟩)

private lemma exists_minCycLabel {c : ℕ → V} {K : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c K ℓ) (hK : 0 < K) :
    ∃ p < K, ℓ (c p) = minCycLabel c K ℓ := by
  have hm : minCycLabel c K ℓ ∈ cycLabelSet c K ℓ :=
    Finset.min'_mem (cycLabelSet c K ℓ) (cycLabelSet_nonempty c K ℓ)
  obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hm
  have hpK : p < K + 1 := Finset.mem_range.mp hp
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hpK) with hEq | hlt
  · refine ⟨0, hK, ?_⟩
    rw [← h.last]
    simpa [hEq] using hpeq
  · exact ⟨p, hlt, hpeq⟩

private lemma exists_firstHit_cyclic {c : ℕ → V} {K : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c K ℓ) (hK : 0 < K) {p : ℕ} (hp : p < K)
    {q : ℕ} (hq : q < K) (hlt : ℓ (c q) < ℓ (c p)) :
    ∃ d, 1 ≤ d ∧ d < K ∧
      (∀ k < d, ℓ (c p) ≤ ℓ (c ((p + k) % K))) ∧
      ℓ (c ((p + d) % K)) = ℓ (c p) - 1 := by
  have hpq : p ≠ q := by
    intro hEq
    rw [hEq] at hlt
    omega
  have hd0 : cycOff K p q < K := cycOff_lt hK
  have hd0pos : 0 < cycOff K p q := by
    rcases Nat.eq_zero_or_pos (cycOff K p q) with h0 | hpos
    · exfalso
      have hqeq : p = q := by
        have h1 : cycPos K p 0 = cycPos K p (cycOff K p q) := by rw [h0]
        rw [cycPos_cycOff (le_of_lt hp) hq] at h1
        simpa [cycPos, Nat.mod_eq_of_lt hp] using h1
      exact hpq hqeq
    · exact hpos
  let S : Set ℕ := {d : ℕ | 1 ≤ d ∧ d < K ∧ ℓ (c ((p + d) % K)) ≤ ℓ (c p) - 1}
  have hS : S.Nonempty := by
    refine ⟨cycOff K p q, hd0pos, hd0, ?_⟩
    have hqeq : (p + cycOff K p q) % K = q := cycPos_cycOff (le_of_lt hp) hq
    rw [hqeq]
    omega
  have hdmem : sInf S ∈ S := Nat.sInf_mem hS
  let d := sInf S
  have hd1 : 1 ≤ d := hdmem.1
  have hdK : d < K := hdmem.2.1
  have hdle : ℓ (c ((p + d) % K)) ≤ ℓ (c p) - 1 := hdmem.2.2
  have hmin : ∀ k < d, ℓ (c p) ≤ ℓ (c ((p + k) % K)) := by
    intro k hkd
    by_cases hk0 : k = 0
    · subst hk0
      simp [Nat.mod_eq_of_lt hp]
    · have hnot : k ∉ S := Nat.notMem_of_lt_sInf hkd
      have hk1 : 1 ≤ k := by omega
      have hkK : k < K := by omega
      have hgt : ¬ ℓ (c ((p + k) % K)) ≤ ℓ (c p) - 1 := by
        intro hle
        exact hnot ⟨hk1, hkK, hle⟩
      omega
  refine ⟨d, hd1, hdK, hmin, ?_⟩
  have hprev : ℓ (c p) ≤ ℓ (c ((p + (d - 1)) % K)) := hmin (d - 1) (by omega)
  have hrew : (p + d) % K = ((p + (d - 1)) % K + 1) % K := by
    rw [show p + d = p + (d - 1) + 1 by omega]
    exact (Nat.mod_add_mod (p + (d - 1)) K 1).symm
  have hstep : |ℓ (c ((p + d) % K)) - ℓ (c ((p + (d - 1)) % K))| ≤ 1 := by
    rw [hrew]
    exact h.label_step_cyclic (Nat.mod_lt _ hK)
  have := abs_le.mp hstep
  omega

private lemma IsLabelledContour.exists_cyclicTarget_lt {c : ℕ → V} {K : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c K ℓ) (hK : 0 < K) {p : ℕ} (hp : p < K)
    {q : ℕ} (hq : q < K) (hlt : ℓ (c q) < ℓ (c p)) :
    ∃ w : V, IsCyclicTarget c K ℓ p (some w) ∧ ℓ w = ℓ (c p) - 1 := by
  obtain ⟨d, hd1, hdK, hmin, hlab⟩ := exists_firstHit_cyclic h hK hp hq hlt
  refine ⟨c ((p + d) % K), ?_, hlab⟩
  refine ⟨d, ?_, rfl, hlab, hmin⟩
  rw [Finset.mem_Icc]
  omega

private lemma IsCyclicCornerGraph.connected {c : ℕ → V} {K : ℕ} {ℓ : V → ℤ}
    {G : SimpleGraph (Option V)} (h : IsLabelledContour c K ℓ) (hK : 0 < K)
    (hG : IsCyclicCornerGraph c K ℓ G) : G.Connected := by
  have hmin := minCycLabel_le h hK
  have hexm := exists_minCycLabel (c := c) (K := K) (ℓ := ℓ) h hK
  have key : ∀ n : ℕ, ∀ p < K, ℓ (c p) = minCycLabel c K ℓ + n →
      G.Reachable (some (c p)) none := by
    intro n
    induction n with
    | zero =>
      intro p hp hlab
      have hT : IsCyclicTarget c K ℓ p none := by
        intro v
        rw [hlab]
        simpa using hmin v
      have hadj : G.Adj (some (c p)) none :=
        (hG (some (c p)) none).2 ⟨p, hp, Or.inl ⟨rfl, hT⟩⟩
      exact hadj.reachable
    | succ n ih =>
      intro p hp hlab
      obtain ⟨q, hq, hqmin⟩ := hexm
      have hltq : ℓ (c q) < ℓ (c p) := by rw [hqmin, hlab]; omega
      obtain ⟨w, hTw, hwlab⟩ := h.exists_cyclicTarget_lt hK hp hq hltq
      obtain ⟨m, hm, hwm, hwlab', hminc⟩ := hTw
      obtain ⟨r, hr, rfl⟩ := h.exists_eq_lt hK w
      have hTwr : IsCyclicTarget c K ℓ p (some (c r)) := ⟨m, hm, hwm, hwlab, hminc⟩
      have hlabq : ℓ (c r) = minCycLabel c K ℓ + n := by
        omega
      have hreachr : G.Reachable (some (c r)) none := ih r hr hlabq
      have hadj : G.Adj (some (c p)) (some (c r)) :=
        (hG (some (c p)) (some (c r))).2 ⟨p, hp, Or.inl ⟨rfl, hTwr⟩⟩
      exact hadj.reachable.trans hreachr
  have hall : ∀ v : V, G.Reachable (some v) none := by
    intro v
    obtain ⟨p, hp, rfl⟩ := h.exists_eq_lt hK v
    have hle : minCycLabel c K ℓ ≤ ℓ (c p) := hmin (c p)
    let n : ℕ := (ℓ (c p) - minCycLabel c K ℓ).toNat
    have hlab : ℓ (c p) = minCycLabel c K ℓ + (n : ℤ) := by
      have hnonneg : 0 ≤ ℓ (c p) - minCycLabel c K ℓ := by omega
      have := Int.toNat_of_nonneg hnonneg
      omega
    exact key n p hp hlab
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none, fun w => ?_⟩
  cases w with
  | none => exact SimpleGraph.Reachable.rfl
  | some v => exact (hall v).symm

private lemma skipBlock_lt {a M N i : ℕ} (hi : i < N) :
    skipBlock a M i < N + M := by
  have hle : skipBlock a M i ≤ N + M := skipBlock_le (by omega)
  by_cases h : i ≤ a
  · rw [skipBlock_of_le h]
    omega
  · rw [skipBlock_of_gt h]
    omega

private lemma cycOff_eq_zero_iff {N a p : ℕ} (ha : a ≤ N) (hp : p < N) :
    cycOff N a p = 0 ↔ p = a % N := by
  constructor
  · intro h
    have := cycPos_cycOff ha hp
    rw [h] at this
    simpa [cycPos] using this.symm
  · intro h
    rcases lt_or_eq_of_le ha with hlt | hEq
    · have hp' : p = a := by
        rw [h, Nat.mod_eq_of_lt hlt]
      rw [hp']
      unfold cycOff
      rw [show a + N - a = N by omega, Nat.mod_self]
    · have hp' : p = 0 := by
        rw [h, hEq, Nat.mod_self]
      rw [hp']
      unfold cycOff
      rw [hEq]
      have h0 : 0 + N - N = 0 := by omega
      rw [h0, Nat.zero_mod]

private lemma cycOff_skipBlock {a M N i : ℕ} (ha : a ≤ N) (hi : i < N)
    (hpos : cycOff N a i ≠ 0) :
    cycOff (N + M) a (skipBlock a M i) = cycOff N a i + M := by
  unfold cycOff at *
  by_cases hle : i ≤ a
  · rw [skipBlock_of_le hle]
    have hlt : i < a := by
      by_contra hge
      have hi_eq : i = a := by omega
      rw [hi_eq] at hpos
      apply hpos
      rw [show a + N - a = N by omega, Nat.mod_self]
    have h1 : (i + N - a) % N = i + N - a := Nat.mod_eq_of_lt (by omega)
    have h2 : (i + (N + M) - a) % (N + M) = i + N - a + M := by
      rw [Nat.mod_eq_of_lt (show i + (N + M) - a < N + M by omega)]
      omega
    rw [h1, h2]
  · have hgt : a < i := by omega
    rw [skipBlock_of_gt hle]
    have h1 : (i + N - a) % N = i - a := by
      calc
        (i + N - a) % N = ((i - a) + N) % N := congrArg (fun x => x % N) (by omega)
        _ = i - a := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i + M + (N + M) - a) % (N + M) = i - a + M := by
      calc
        (i + M + (N + M) - a) % (N + M) = ((i - a + M) + (N + M)) % (N + M) :=
          congrArg (fun x => x % (N + M)) (by omega)
        _ = i - a + M := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]

private lemma cycPos_skipBlock {a M N i k : ℕ} (ha : a ≤ N) (hi : i < N)
    (hpos : cycOff N a i ≠ 0) (hk : cycOff N a i + k < N) :
    cycPos (N + M) a (cycOff N a i + M + k) = skipBlock a M ((i + k) % N) := by
  have hN : 0 < N := by omega
  let j := (i + k) % N
  have hj : j < N := Nat.mod_lt _ hN
  have hoffj : cycOff N a j = cycOff N a i + k := by
    rw [cycOff_cycPos_add ha hi]
    exact Nat.mod_eq_of_lt hk
  have hposj : cycOff N a j ≠ 0 := by rw [hoffj]; omega
  have hjlt : skipBlock a M j < N + M := skipBlock_lt hj
  have h1 : cycOff (N + M) a (skipBlock a M j) = cycOff N a i + M + k := by
    rw [cycOff_skipBlock ha hj hposj, hoffj]
    omega
  have h2 : cycPos (N + M) a (cycOff N a i + M + k) =
      cycPos (N + M) a (cycOff (N + M) a (skipBlock a M j)) := by
    rw [h1]
  rw [h2, cycPos_cycOff (by omega) hjlt]

private lemma label_c0_mod_a {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i))) (ha : a ≤ N) :
    ℓ₀ (c₀ (a % N)) = ℓ (c a) := by
  have hmod : c₀ (a % N) = c₀ a := by
    rcases eq_or_lt_of_le ha with hEq | hlt
    · rw [hEq, Nat.mod_self]
      exact h₀.last.symm
    · rw [Nat.mod_eq_of_lt hlt]
  rw [hmod, hℓ a ha, skipBlock_a]

private noncomputable def liftVertex (c : ℕ → V) (c₀ : ℕ → V₀) (a M N : ℕ)
    (h₀ : IsLabelledContour c₀ N ℓ₀) (v : V₀) : V :=
  c (skipBlock a M (Classical.choose (h₀.exists_eq v)))

private noncomputable def liftOption (c : ℕ → V) (c₀ : ℕ → V₀) (a M N : ℕ)
    (h₀ : IsLabelledContour c₀ N ℓ₀) (x : Option V₀) : Option V :=
  x.map (liftVertex c c₀ a M N h₀)

private lemma liftOption_some_c0 {a M N : ℕ}
    (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    {i : ℕ} (hi : i ≤ N) :
    liftOption (V := V) (V₀ := V₀) c c₀ a M N h₀ (some (c₀ i)) =
      some (c (skipBlock a M i)) := by
  unfold liftOption liftVertex
  simp only [Option.map_some]
  have hp : Classical.choose (h₀.exists_eq (c₀ i)) ≤ N :=
    (Classical.choose_spec (h₀.exists_eq (c₀ i))).1
  have hpc : c₀ (Classical.choose (h₀.exists_eq (c₀ i))) = c₀ i :=
    (Classical.choose_spec (h₀.exists_eq (c₀ i))).2
  rw [(hcc _ hp i hi).1 hpc]

private lemma liftOption_none {a M N : ℕ} (h₀ : IsLabelledContour c₀ N ℓ₀) :
    liftOption (V := V) (V₀ := V₀) c c₀ a M N h₀ none = none := rfl

private lemma c_skipBlock_mod_a {a M N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c (N + M) ℓ) (ha : a ≤ N) (hb : c a = c (a + M)) :
    c (skipBlock a M (a % N)) = c a := by
  rcases lt_or_eq_of_le ha with hlt | hEq
  · have hmod : a % N = a := Nat.mod_eq_of_lt hlt
    rw [hmod, skipBlock_a]
  · have hmod : a % N = 0 := by rw [hEq, Nat.mod_self]
    rw [hmod, skipBlock_eq_zero, hEq]
    have hb' : c N = c (N + M) := by rw [← hEq]; exact hb
    exact (hb'.trans h.last).symm

private lemma c_mod_self_a {a M N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c (N + M) ℓ) (ha : a ≤ N) : c (a % (N + M)) = c a := by
  rcases lt_or_ge a (N + M) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
  · have hM0 : M = 0 := by omega
    have haN : a = N := by omega
    have hmod : a % (N + M) = 0 := by
      rw [show a = N + M by omega, Nat.mod_self]
    rw [hmod]
    have hlast' : c N = c 0 := by
      have := h.last
      rwa [show N + M = N by omega] at this
    rw [show a = N by omega]
    exact hlast'.symm

private lemma liftVertex_eq {a M N : ℕ}
    (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    {v : V₀} {p : ℕ} (hp : p ≤ N) (hvp : c₀ p = v) :
    liftVertex c c₀ a M N h₀ v = c (skipBlock a M p) := by
  unfold liftVertex
  have hchp : Classical.choose (h₀.exists_eq v) ≤ N :=
    (Classical.choose_spec (h₀.exists_eq v)).1
  have hchc : c₀ (Classical.choose (h₀.exists_eq v)) = v :=
    (Classical.choose_spec (h₀.exists_eq v)).2
  exact (hcc _ hchp p hp).1 (by rw [hchc, hvp])

private lemma liftVertex_label {a M N : ℕ}
    (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (v : V₀) : ℓ (liftVertex c c₀ a M N h₀ v) = ℓ₀ v := by
  unfold liftVertex
  have hchp : Classical.choose (h₀.exists_eq v) ≤ N :=
    (Classical.choose_spec (h₀.exists_eq v)).1
  have hchc : c₀ (Classical.choose (h₀.exists_eq v)) = v :=
    (Classical.choose_spec (h₀.exists_eq v)).2
  conv_rhs => rw [← hchc]
  exact (hℓ _ hchp).symm

private lemma adj_of_cyclicTarget_high {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    {G : SimpleGraph (Option V)}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG : IsCyclicCornerGraph c (N + M) ℓ G)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N)
    {i : ℕ} (hi : i < N) {v : V₀}
    (hT : IsCyclicTarget c₀ N ℓ₀ i (some v))
    (hv : ℓ (c a) ≤ ℓ₀ v) :
    G.Adj (some (c (skipBlock a M i))) (some (liftVertex c c₀ a M N h₀ v)) := by
  obtain ⟨m, hmIcc, hcm, hlabv, hmin⟩ := hT
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
  have hmNle : m ≤ N := (Finset.mem_Icc.mp hmIcc).2
  have hmN : m < N := by
    rcases lt_or_ge m N with hlt | hge
    · exact hlt
    · have hmeq : m = N := by omega
      rw [hmeq, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at hcm
      rw [hcm] at hlabv
      omega
  have hgi : ℓ (c a) + 1 ≤ ℓ₀ (c₀ i) := by omega
  have hmoda : ℓ₀ (c₀ (a % N)) = ℓ (c a) := label_c0_mod_a h₀ hℓ ha
  have hpos : cycOff N a i ≠ 0 := by
    intro h0
    have hia : i = a % N := (cycOff_eq_zero_iff ha hi).1 h0
    have hlab_eq : ℓ₀ (c₀ i) = ℓ (c a) := by
      rw [hia]
      exact hmoda
    omega
  have hne : ∀ k < m, cycOff N a ((i + k) % N) ≠ 0 := by
    intro k hk h0
    have hjk : (i + k) % N = a % N := (cycOff_eq_zero_iff ha (Nat.mod_lt _ hN)).1 h0
    have hlabk : ℓ₀ (c₀ ((i + k) % N)) = ℓ (c a) := by
      rw [hjk]
      exact hmoda
    have hge := hmin k hk
    omega
  have hMple : cycOff N a i + m ≤ N := by
    have hofflt : cycOff N a i < N := cycOff_lt hN
    by_contra hgt
    have hkm : N - cycOff N a i < m := by omega
    have hzero : cycOff N a ((i + (N - cycOff N a i)) % N) = 0 := by
      rw [cycOff_cycPos_add ha hi]
      rw [show cycOff N a i + (N - cycOff N a i) = N by omega, Nat.mod_self]
    exact hne (N - cycOff N a i) hkm hzero
  let j := (i + m) % N
  have hj : j < N := Nat.mod_lt _ hN
  have hoj : cycOff N a j = (cycOff N a i + m) % N := by
    rw [cycOff_cycPos_add ha hi]
  have hlift : liftVertex c c₀ a M N h₀ v = c (skipBlock a M j) := by
    have hvj : c₀ j = v := hcm
    exact liftVertex_eq h₀ hcc hj.le hvj
  have hcyc_lt : ∀ k, k < m → (skipBlock a M i + k) % (N + M) =
      cycPos (N + M) a (cycOff N a i + M + k) := by
    intro k hk
    have h1 : cycOff (N + M) a (skipBlock a M i) = cycOff N a i + M :=
      cycOff_skipBlock ha hi hpos
    have h2 := cycPos_cycOff_add (K := N + M) (a := a) (p := skipBlock a M i) (k := k)
      (by omega) (skipBlock_lt hi)
    rw [h1] at h2
    have h3 : cycOff N a i + M + k < N + M := by omega
    rw [Nat.mod_eq_of_lt h3] at h2
    exact h2.symm
  have hvertex : c ((skipBlock a M i + m) % (N + M)) =
      liftVertex c c₀ a M N h₀ v := by
    have h1 : cycOff (N + M) a (skipBlock a M i) = cycOff N a i + M :=
      cycOff_skipBlock ha hi hpos
    have h2 := cycPos_cycOff_add (K := N + M) (a := a) (p := skipBlock a M i) (k := m)
      (by omega) (skipBlock_lt hi)
    rw [h1] at h2
    have hcyc_eq :
        (skipBlock a M i + m) % (N + M) =
          cycPos (N + M) a (cycOff N a i + M + m) := by
      rcases lt_or_eq_of_le hMple with hlt | heq
      · rw [Nat.mod_eq_of_lt (show cycOff N a i + M + m < N + M by omega)] at h2
        exact h2.symm
      · have hL : cycOff N a i + M + m = N + M := by omega
        rw [hL, Nat.mod_self] at h2
        have h3 : cycPos (N + M) a (cycOff N a i + M + m) =
            cycPos (N + M) a 0 := by
          rw [hL]
          unfold cycPos
          rw [Nat.add_mod_right, add_zero]
        rw [h3]
        exact h2.symm
    rw [hcyc_eq]
    rcases lt_or_eq_of_le hMple with hlt | heq
    · rw [cycPos_skipBlock ha hi hpos (by omega : cycOff N a i + m < N)]
      exact hlift.symm
    · have hL : cycOff N a i + M + m = N + M := by omega
      have hzero : cycPos (N + M) a (cycOff N a i + M + m) = a % (N + M) := by
        rw [hL]
        simp [cycPos]
      rw [hzero, c_mod_self_a h ha]
      have hmodj : j = a % N := by
        apply (cycOff_eq_zero_iff ha hj).1
        rw [hoj, show cycOff N a i + m = N by omega, Nat.mod_self]
      have hvj : c₀ j = v := hcm
      have hv' : c₀ (a % N) = v := by rw [← hmodj]; exact hvj
      have hpa : a % N ≤ N := (Nat.mod_lt a hN).le
      rw [liftVertex_eq h₀ hcc hpa hv']
      exact (c_skipBlock_mod_a h ha hb).symm
  have hlabel : ℓ (liftVertex c c₀ a M N h₀ v) =
      ℓ (c (skipBlock a M i)) - 1 := by
    rw [liftVertex_label h₀ hℓ v, ← hℓ i hi.le, hlabv]
  have hmin' : ∀ k < m,
      ℓ (c (skipBlock a M i)) ≤ ℓ (c ((skipBlock a M i + k) % (N + M))) := by
    intro k hk
    rw [hcyc_lt k hk]
    rw [cycPos_skipBlock ha hi hpos (by omega : cycOff N a i + k < N)]
    have hklt : (i + k) % N < N := Nat.mod_lt _ hN
    rw [← hℓ i hi.le, ← hℓ ((i + k) % N) hklt.le]
    exact hmin k hk
  have hTarg : IsCyclicTarget c (N + M) ℓ (skipBlock a M i)
      (some (liftVertex c c₀ a M N h₀ v)) :=
    ⟨m, by rw [Finset.mem_Icc]; omega, hvertex, hlabel, hmin'⟩
  exact (hG _ _).2 ⟨skipBlock a M i, skipBlock_lt hi, Or.inl ⟨rfl, hTarg⟩⟩

private lemma adj_liftOption_high {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    {G : SimpleGraph (Option V)} {G₀ : SimpleGraph (Option V₀)}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG : IsCyclicCornerGraph c (N + M) ℓ G) (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {u v : V₀}
    (hxy : G₀.Adj (some u) (some v))
    (hu : ℓ (c a) ≤ ℓ₀ u) (hv : ℓ (c a) ≤ ℓ₀ v) :
    G.Adj (liftOption c c₀ a M N h₀ (some u)) (liftOption c c₀ a M N h₀ (some v)) := by
  rcases (hG₀ (some u) (some v)).1 hxy with ⟨i, hiN, ⟨hu_eq, hT⟩ | ⟨hv_eq, hT⟩⟩
  · have hui : u = c₀ i := Option.some.inj hu_eq
    have hlu : liftVertex c c₀ a M N h₀ u = c (skipBlock a M i) := by
      rw [hui]
      exact liftVertex_eq h₀ hcc hiN.le rfl
    change G.Adj (some (liftVertex c c₀ a M N h₀ u))
      (some (liftVertex c c₀ a M N h₀ v))
    rw [hlu]
    exact adj_of_cyclicTarget_high h h₀ hG ha hb hcc hℓ hN hiN hT hv
  · have hvi : v = c₀ i := Option.some.inj hv_eq
    have hlv : liftVertex c c₀ a M N h₀ v = c (skipBlock a M i) := by
      rw [hvi]
      exact liftVertex_eq h₀ hcc hiN.le rfl
    change G.Adj (some (liftVertex c c₀ a M N h₀ u))
      (some (liftVertex c c₀ a M N h₀ v))
    rw [hlv]
    exact (adj_of_cyclicTarget_high h h₀ hG ha hb hcc hℓ hN hiN hT hu).symm

private noncomputable def blockExtLabel (c₀ : ℕ → V₀) (N : ℕ) (ℓ₀ : V₀ → ℤ) :
    Option V₀ → ℤ
  | none => minCycLabel c₀ N ℓ₀ - 1
  | some v => ℓ₀ v

private lemma blockExtLabel_some (c₀ : ℕ → V₀) (N : ℕ) (ℓ₀ : V₀ → ℤ) (v : V₀) :
    blockExtLabel c₀ N ℓ₀ (some v) = ℓ₀ v := rfl

private lemma blockExtLabel_none (c₀ : ℕ → V₀) (N : ℕ) (ℓ₀ : V₀ → ℤ) :
    blockExtLabel c₀ N ℓ₀ none = minCycLabel c₀ N ℓ₀ - 1 := rfl

private lemma minCycLabel_sub_one_lt_a {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (ha : a ≤ N) (hN : 0 < N) :
    minCycLabel c₀ N ℓ₀ - 1 < ℓ (c a) := by
  have hle := minCycLabel_le h₀ hN (c₀ a)
  rw [hℓ a ha, skipBlock_a] at hle
  omega

private lemma abs_blockExtLabel_sub_le_one_of_adj {N : ℕ} {ℓ₀ : V₀ → ℤ}
    {G₀ : SimpleGraph (Option V₀)}
    (h₀ : IsLabelledContour c₀ N ℓ₀) (hN : 0 < N)
    (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    {x y : Option V₀} (hxy : G₀.Adj x y) :
    |blockExtLabel c₀ N ℓ₀ x - blockExtLabel c₀ N ℓ₀ y| ≤ 1 := by
  rcases (hG₀ x y).1 hxy with ⟨i, hiN, ⟨rfl, hT⟩ | ⟨rfl, hT⟩⟩
  · cases y with
    | none =>
      have hminlab : ℓ₀ (c₀ i) = minCycLabel c₀ N ℓ₀ := by
        have hle1 : ℓ₀ (c₀ i) ≤ minCycLabel c₀ N ℓ₀ := by
          obtain ⟨q, hq, hqmin⟩ := exists_minCycLabel h₀ hN
          rw [← hqmin]
          exact hT (c₀ q)
        have hle2 : minCycLabel c₀ N ℓ₀ ≤ ℓ₀ (c₀ i) := minCycLabel_le h₀ hN (c₀ i)
        omega
      change |ℓ₀ (c₀ i) - (minCycLabel c₀ N ℓ₀ - 1)| ≤ 1
      rw [hminlab]
      have h1 : minCycLabel c₀ N ℓ₀ - (minCycLabel c₀ N ℓ₀ - 1) = 1 := by omega
      rw [h1, abs_one]
    | some v =>
      obtain ⟨m, hm, hcm, hlab, hminc⟩ := hT
      change |ℓ₀ (c₀ i) - ℓ₀ v| ≤ 1
      have h1 : ℓ₀ (c₀ i) - ℓ₀ v = 1 := by omega
      rw [h1, abs_one]
  · rw [abs_sub_comm]
    cases x with
    | none =>
      have hminlab : ℓ₀ (c₀ i) = minCycLabel c₀ N ℓ₀ := by
        have hle1 : ℓ₀ (c₀ i) ≤ minCycLabel c₀ N ℓ₀ := by
          obtain ⟨q, hq, hqmin⟩ := exists_minCycLabel h₀ hN
          rw [← hqmin]
          exact hT (c₀ q)
        have hle2 : minCycLabel c₀ N ℓ₀ ≤ ℓ₀ (c₀ i) := minCycLabel_le h₀ hN (c₀ i)
        omega
      change |ℓ₀ (c₀ i) - (minCycLabel c₀ N ℓ₀ - 1)| ≤ 1
      rw [hminlab]
      have h1 : minCycLabel c₀ N ℓ₀ - (minCycLabel c₀ N ℓ₀ - 1) = 1 := by omega
      rw [h1, abs_one]
    | some v =>
      obtain ⟨m, hm, hcm, hlab, hminc⟩ := hT
      change |ℓ₀ (c₀ i) - ℓ₀ v| ≤ 1
      have h1 : ℓ₀ (c₀ i) - ℓ₀ v = 1 := by omega
      rw [h1, abs_one]

private lemma abs_blockExtLabel_sub_le_walk {N : ℕ} {ℓ₀ : V₀ → ℤ}
    {G₀ : SimpleGraph (Option V₀)}
    (h₀ : IsLabelledContour c₀ N ℓ₀) (hN : 0 < N)
    (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀) :
    ∀ {x y : Option V₀} (P : G₀.Walk x y),
      |blockExtLabel c₀ N ℓ₀ x - blockExtLabel c₀ N ℓ₀ y| ≤ P.length := by
  intro x y P
  induction P with
  | nil => simp
  | cons hadj P ih =>
    rename_i u v w
    have h1 := abs_blockExtLabel_sub_le_one_of_adj h₀ hN hG₀ hadj
    have htri : |blockExtLabel c₀ N ℓ₀ u - blockExtLabel c₀ N ℓ₀ w| ≤
        |blockExtLabel c₀ N ℓ₀ u - blockExtLabel c₀ N ℓ₀ v| +
          |blockExtLabel c₀ N ℓ₀ v - blockExtLabel c₀ N ℓ₀ w| := by
      have heq : blockExtLabel c₀ N ℓ₀ u - blockExtLabel c₀ N ℓ₀ w =
          (blockExtLabel c₀ N ℓ₀ u - blockExtLabel c₀ N ℓ₀ v) +
            (blockExtLabel c₀ N ℓ₀ v - blockExtLabel c₀ N ℓ₀ w) := by omega
      rw [heq]
      exact abs_add_le _ _
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    omega

private lemma exists_walk_liftOption {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    {G : SimpleGraph (Option V)} {G₀ : SimpleGraph (Option V₀)}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG : IsCyclicCornerGraph c (N + M) ℓ G) (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {x y : Option V₀} (P : G₀.Walk x y)
    (hP : ∀ t ≤ P.length, ℓ (c a) ≤ blockExtLabel c₀ N ℓ₀ (P.getVert t)) :
    ∃ Q : G.Walk (liftOption c c₀ a M N h₀ x) (liftOption c c₀ a M N h₀ y),
      Q.length = P.length := by
  induction P with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons hadj w ih =>
    rename_i x v y
    have hP_w : ∀ t ≤ w.length, ℓ (c a) ≤ blockExtLabel c₀ N ℓ₀ (w.getVert t) := by
      intro t ht
      have h1 := hP (t + 1) (by rw [SimpleGraph.Walk.length_cons]; omega)
      simpa using h1
    obtain ⟨w', hw'⟩ := ih hP_w
    have hP0 : ℓ (c a) ≤ blockExtLabel c₀ N ℓ₀ x := by
      have := hP 0 (by omega)
      simpa using this
    have hP1 : ℓ (c a) ≤ blockExtLabel c₀ N ℓ₀ v := by
      have := hP 1 (by rw [SimpleGraph.Walk.length_cons]; omega)
      simpa using this
    have hlt := minCycLabel_sub_one_lt_a (a := a) (M := M) (N := N) h₀ hℓ ha hN
    have hxne : x ≠ none := by
      intro hxnone
      rw [hxnone, blockExtLabel_none] at hP0
      omega
    have hvne : v ≠ none := by
      intro hvnone
      rw [hvnone, blockExtLabel_none] at hP1
      omega
    cases x with
    | none => exact absurd rfl hxne
    | some u =>
      cases v with
      | none => exact absurd rfl hvne
      | some u' =>
        have hxu : ℓ (c a) ≤ ℓ₀ u := by simpa [blockExtLabel_some] using hP0
        have hvu : ℓ (c a) ≤ ℓ₀ u' := by simpa [blockExtLabel_some] using hP1
        have hadjL : G.Adj (liftOption c c₀ a M N h₀ (some u))
            (liftOption c c₀ a M N h₀ (some u')) :=
          adj_liftOption_high h h₀ hG hG₀ ha hb hcc hℓ hN hadj hxu hvu
        refine ⟨SimpleGraph.Walk.cons hadjL w', ?_⟩
        rw [SimpleGraph.Walk.length_cons, hw', SimpleGraph.Walk.length_cons]

/-- **Removing a block does not change the short distances.** If the distance of two vertices in
the graph drawn from the corners of `c₀` is at most the sum of their labels minus twice the label
of the vertex where the block is removed, then their distance in the graph drawn from the corners
of `c` is at most this distance. -/
theorem IsCyclicCornerGraph.dist_skipBlock_le_dist
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG : IsCyclicCornerGraph c (N + M) ℓ G)
    (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hlow : 2 * ℓ (c a) ≤
      ℓ₀ (c₀ i) + ℓ₀ (c₀ j) - G₀.dist (some (c₀ i)) (some (c₀ j))) :
    G.dist (some (c (skipBlock a M i))) (some (c (skipBlock a M j))) ≤
      G₀.dist (some (c₀ i)) (some (c₀ j)) := by
  by_cases hN : N = 0
  · subst hN
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0
    subst hj0
    simp [skipBlock_eq_zero, SimpleGraph.dist_self]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    obtain ⟨ω, hωlen⟩ :=
      (hG₀.connected h₀ hNpos (some (c₀ i)) (some (c₀ j))).exists_walk_length_eq_dist
    have hwalk_high : ∀ t ≤ ω.length,
        ℓ (c a) ≤ blockExtLabel c₀ N ℓ₀ (ω.getVert t) := by
      intro t ht
      have htake_len : (ω.take t).length = t := by
        rw [SimpleGraph.Walk.take_length]
        exact Nat.min_eq_left ht
      have h1 := abs_blockExtLabel_sub_le_walk h₀ hNpos hG₀ (ω.take t)
      rw [htake_len, blockExtLabel_some] at h1
      have h1' : ℓ₀ (c₀ i) - (t : ℤ) ≤ blockExtLabel c₀ N ℓ₀ (ω.getVert t) := by
        have := (abs_le.mp h1).2
        omega
      have hdrop_len : (ω.drop t).length = ω.length - t := by
        rw [SimpleGraph.Walk.drop_length]
      have h2 := abs_blockExtLabel_sub_le_walk h₀ hNpos hG₀ (ω.drop t)
      rw [hdrop_len, blockExtLabel_some] at h2
      have h2' : ℓ₀ (c₀ j) - ((ω.length - t : ℕ) : ℤ) ≤
          blockExtLabel c₀ N ℓ₀ (ω.getVert t) := by
        have := (abs_le.mp h2).1
        omega
      rw [hωlen] at h2'
      have ht' : t ≤ G₀.dist (some (c₀ i)) (some (c₀ j)) := by omega
      omega
    obtain ⟨ω', hω'len⟩ :=
      exists_walk_liftOption h h₀ hG hG₀ ha hb hcc hℓ hNpos ω hwalk_high
    have hstart : liftOption c c₀ a M N h₀ (some (c₀ i)) =
        some (c (skipBlock a M i)) := liftOption_some_c0 h₀ hcc hi
    have hend : liftOption c c₀ a M N h₀ (some (c₀ j)) =
        some (c (skipBlock a M j)) := liftOption_some_c0 h₀ hcc hj
    have hwalk : ∃ Q : G.Walk (some (c (skipBlock a M i)))
        (some (c (skipBlock a M j))), Q.length = ω.length := by
      refine ⟨ω'.copy hstart hend, ?_⟩
      rw [SimpleGraph.Walk.length_copy, hω'len]
    obtain ⟨Q, hQlen⟩ := hwalk
    have hdist_le : G.dist (some (c (skipBlock a M i)))
        (some (c (skipBlock a M j))) ≤ Q.length := SimpleGraph.dist_le Q
    rw [hQlen, hωlen] at hdist_le
    exact hdist_le

private def hitSet (c : ℕ → V) (N a : ℕ) (ℓ : V → ℤ) (x : ℤ) : Set ℕ :=
  {m : ℕ | m < N ∧ ℓ (c (cycPos N a m)) ≤ x}

private noncomputable def cycK (c : ℕ → V) (N a : ℕ) (ℓ : V → ℤ) (x : ℤ) : Option V :=
  if _h : (hitSet c N a ℓ x).Nonempty then
    some (c (cycPos N a (sInf (hitSet c N a ℓ x))))
  else none

private lemma c_cycPos_zero {c : ℕ → V} {N a : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) (ha : a ≤ N) :
    c (cycPos N a 0) = c a := by
  unfold cycPos
  rw [add_zero]
  rcases lt_or_eq_of_le ha with hlt | hEq
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [hEq, Nat.mod_self, ← h.last]

private lemma cycK_eq_none_iff (c : ℕ → V) (N a : ℕ) (ℓ : V → ℤ) (x : ℤ) :
    cycK c N a ℓ x = none ↔ ∀ m < N, x < ℓ (c (cycPos N a m)) := by
  unfold cycK hitSet
  split_ifs with hcond
  · constructor
    · intro hsome
      exact hsome.elim
    · intro hfor
      obtain ⟨m, hm, hle⟩ := hcond
      have := hfor m hm
      omega
  · constructor
    · intro _ m hm
      by_contra hlt
      exact hcond ⟨m, hm, le_of_not_gt hlt⟩
    · intro _; rfl

private lemma cycK_some_spec (c : ℕ → V) (N a : ℕ) (ℓ : V → ℤ) (x : ℤ) {v : V}
    (h : cycK c N a ℓ x = some v) :
    ∃ m < N, v = c (cycPos N a m) ∧ ℓ v ≤ x ∧ ∀ k < m, x < ℓ (c (cycPos N a k)) := by
  unfold cycK hitSet at h
  split_ifs at h with hne
  · have hinj : v = c (cycPos N a (sInf {m | m < N ∧ ℓ (c (cycPos N a m)) ≤ x})) :=
      (Option.some.inj h).symm
    have hmem : sInf {m | m < N ∧ ℓ (c (cycPos N a m)) ≤ x} ∈
        {m | m < N ∧ ℓ (c (cycPos N a m)) ≤ x} := Nat.sInf_mem hne
    have hsInfN : sInf {m | m < N ∧ ℓ (c (cycPos N a m)) ≤ x} < N := hmem.1
    refine ⟨sInf _, hsInfN, hinj, ?_, ?_⟩
    · rw [hinj]
      exact hmem.2
    · intro k hk
      by_contra hlt
      have hkS : k < N ∧ ℓ (c (cycPos N a k)) ≤ x :=
        ⟨by omega, le_of_not_gt hlt⟩
      exact (not_lt_of_ge (Nat.sInf_le hkS)) hk

private lemma cycK_eq_some_of_first (c : ℕ → V) (N a : ℕ) (ℓ : V → ℤ) (x : ℤ) {m : ℕ}
    (hmN : m < N) (hle : ℓ (c (cycPos N a m)) ≤ x)
    (hmin : ∀ k < m, x < ℓ (c (cycPos N a k))) :
    cycK c N a ℓ x = some (c (cycPos N a m)) := by
  unfold cycK hitSet
  have hne : (∃ j, j < N ∧ ℓ (c (cycPos N a j)) ≤ x) := ⟨m, hmN, hle⟩
  split_ifs with hcond
  · have hsInf : sInf {j | j < N ∧ ℓ (c (cycPos N a j)) ≤ x} = m := by
      apply le_antisymm
      · exact Nat.sInf_le ⟨hmN, hle⟩
      · by_contra hlt
        have hslt : sInf {j | j < N ∧ ℓ (c (cycPos N a j)) ≤ x} < m := by omega
        have hmem := Nat.sInf_mem hcond
        have hmemN : sInf {j | j < N ∧ ℓ (c (cycPos N a j)) ≤ x} < N := hmem.1
        have hlt2 := hmin (sInf _) hslt
        exact (not_lt_of_ge hmem.2) hlt2
    rw [hsInf]
  · exact (hcond hne).elim

private lemma cycK_self {c : ℕ → V} {N a : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) (hN : 0 < N) (ha : a ≤ N) :
    cycK c N a ℓ (ℓ (c a)) = some (c a) := by
  have hmem : 0 ∈ hitSet c N a ℓ (ℓ (c a)) := by
    refine ⟨hN, ?_⟩
    rw [c_cycPos_zero h ha]
  unfold cycK hitSet
  have hne : (∃ m, m < N ∧ ℓ (c (cycPos N a m)) ≤ ℓ (c a)) := ⟨0, hmem⟩
  split_ifs with hcond
  · have hsInf : sInf {m | m < N ∧ ℓ (c (cycPos N a m)) ≤ ℓ (c a)} = 0 := by
      apply le_antisymm
      · exact Nat.sInf_le hmem
      · exact Nat.zero_le _
    rw [hsInf, c_cycPos_zero h ha]
  · exact (hcond hne).elim

private lemma cycK_label_eq {c : ℕ → V} {N a : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c N ℓ) (hN : 0 < N) (ha : a ≤ N)
    {x : ℤ} (hx : x ≤ ℓ (c (cycPos N a 0))) {v : V}
    (hk : cycK c N a ℓ x = some v) : ℓ v = x := by
  obtain ⟨m, hmN, hvm, hle, hmin⟩ := cycK_some_spec c N a ℓ x hk
  rw [hvm] at hle ⊢
  rcases eq_or_lt_of_le (Nat.zero_le m) with h0 | hpos
  · have hm0 : m = 0 := h0.symm
    rw [hm0] at hle
    rw [hm0]
    omega
  · let k := m - 1
    have hkm : k < m := by omega
    have hklt : k < N := by omega
    have hgt := hmin k hkm
    have hcyc : cycPos N a m = (cycPos N a k + 1) % N := by
      have h1 := cycPos_cycOff_add' (K := N) (a := a) (m := k) (k := 1) ha hklt
      have hmk : (k + 1) % N = m := by
        rw [show k + 1 = m by omega]
        exact Nat.mod_eq_of_lt hmN
      rw [hmk] at h1
      exact h1
    have hstep : |ℓ (c (cycPos N a m)) - ℓ (c (cycPos N a k))| ≤ 1 := by
      rw [hcyc]
      exact h.label_step_cyclic (cycPos_lt hN)
    have := abs_le.mp hstep
    omega

private lemma cycK_adj_or_both_none {c : ℕ → V} {N a : ℕ} {ℓ : V → ℤ}
    {G : SimpleGraph (Option V)} (h : IsLabelledContour c N ℓ) (hN : 0 < N) (ha : a ≤ N)
    (hG : IsCyclicCornerGraph c N ℓ G) {x : ℤ} (hx : x ≤ ℓ (c (cycPos N a 0))) :
    G.Adj (cycK c N a ℓ x) (cycK c N a ℓ (x - 1)) ∨
      (cycK c N a ℓ x = none ∧ cycK c N a ℓ (x - 1) = none) := by
  by_cases hnone : cycK c N a ℓ x = none
  · have hfor : ∀ m < N, x < ℓ (c (cycPos N a m)) := (cycK_eq_none_iff c N a ℓ x).1 hnone
    have hnone' : cycK c N a ℓ (x - 1) = none := by
      rw [cycK_eq_none_iff]
      intro m hm
      have := hfor m hm
      omega
    exact Or.inr ⟨hnone, hnone'⟩
  · cases hk : cycK c N a ℓ x with
    | none => exact absurd hk hnone
    | some v =>
      obtain ⟨m, hmN, hvm, hle, hmin⟩ := cycK_some_spec c N a ℓ x hk
      have hlabm : ℓ (c (cycPos N a m)) = x := by
        rw [← hvm]
        exact cycK_label_eq h hN ha hx hk
      have hiN : cycPos N a m < N := cycPos_lt hN
      by_cases hnone1 : cycK c N a ℓ (x - 1) = none
      · have hT : IsCyclicTarget c N ℓ (cycPos N a m) none := by
          intro w
          have hfor1 : ∀ j < N, x - 1 < ℓ (c (cycPos N a j)) :=
            (cycK_eq_none_iff c N a ℓ (x - 1)).1 hnone1
          obtain ⟨p, hp, rfl⟩ := h.exists_eq_lt hN w
          have hp_eq : p = cycPos N a (cycOff N a p) := (cycPos_cycOff ha hp).symm
          rw [hlabm, hp_eq]
          have := hfor1 (cycOff N a p) (cycOff_lt hN)
          omega
        have hadj : G.Adj (some (c (cycPos N a m))) none :=
          (hG (some (c (cycPos N a m))) none).2
            ⟨cycPos N a m, hiN, Or.inl ⟨rfl, hT⟩⟩
        rw [hvm, hnone1]
        exact Or.inl hadj
      · cases hk1 : cycK c N a ℓ (x - 1) with
        | none => exact absurd hk1 hnone1
        | some w =>
          obtain ⟨m1, hm1N, hwm1, hle1, hmin1⟩ := cycK_some_spec c N a ℓ (x - 1) hk1
          have hlabm1 : ℓ (c (cycPos N a m1)) = x - 1 := by
            rw [← hwm1]
            exact cycK_label_eq h hN ha (by omega) hk1
          have hm1gt : m < m1 := by
            rcases lt_trichotomy m1 m with hlt | heq | hgt
            · have := hmin m1 hlt
              omega
            · subst heq
              rw [hwm1, hlabm] at hle1
              omega
            · exact hgt
          let d := m1 - m
          have hd1 : 1 ≤ d := by omega
          have hdN : d < N := by omega
          have hT : IsCyclicTarget c N ℓ (cycPos N a m) (some (c (cycPos N a m1))) := by
            refine ⟨d, Finset.mem_Icc.mpr ⟨hd1, by omega⟩, ?_, ?_, ?_⟩
            · have h1 := cycPos_cycOff_add' (K := N) (a := a) (m := m) (k := d) ha hmN
              have hmd : (m + d) % N = m1 := by
                rw [show m + d = m1 by omega]
                exact Nat.mod_eq_of_lt hm1N
              rw [hmd] at h1
              exact congrArg c h1.symm
            · rw [hlabm1, hlabm]
            · intro k hk
              have hkN : k < N := by omega
              have h1 := cycPos_cycOff_add' (K := N) (a := a) (m := m) (k := k) ha hmN
              rw [← h1]
              have hmk : m + k < m1 := by omega
              have hmkN : m + k < N := by omega
              rw [Nat.mod_eq_of_lt hmkN]
              by_cases hk0 : k = 0
              · subst hk0
                simp [add_zero]
              · have hge := hmin1 (m + k) hmk
                rw [hlabm]
                omega
          have hadj : G.Adj (some (c (cycPos N a m))) (some (c (cycPos N a m1))) :=
            (hG _ _).2 ⟨cycPos N a m, hiN, Or.inl ⟨rfl, hT⟩⟩
          rw [hvm, hwm1]
          exact Or.inl hadj

private def outToN (M off : ℕ) : ℕ := if off ≤ M then 0 else off - M

private lemma outToN_of_le {M off : ℕ} (h : off ≤ M) : outToN M off = 0 := by
  simp [outToN, h]

private lemma outToN_of_gt {M off : ℕ} (h : M < off) : outToN M off = off - M := by
  simp [outToN, show ¬ off ≤ M by omega]

private lemma outToN_M_add (M k : ℕ) : outToN M (M + k) = k := by
  unfold outToN
  by_cases h : M + k ≤ M
  · have hk : k = 0 := by omega
    subst hk
    simp
  · simp [h]

private lemma outToN_lt {M N off : ℕ} (hN : 0 < N) (hoff : off < N + M) :
    outToN M off < N := by
  unfold outToN
  split_ifs with h
  · exact hN
  · omega

private lemma cycOff_N_le_of_le {N mi x : ℕ} (_hmi : mi < N) (hx : x < N) (h : mi ≤ x) :
    cycOff N mi x = x - mi := by
  unfold cycOff
  have h1 : x + N - mi = (x - mi) + N := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cycOff_N_le_of_gt {N mi x : ℕ} (hmi : mi < N) (_hx : x < N) (h : x < mi) :
    cycOff N mi x = N - mi + x := by
  unfold cycOff
  have h2 : x + N - mi < N := by omega
  have h3 : N - mi + x = x + N - mi := by omega
  rw [h3, Nat.mod_eq_of_lt h2]

private lemma cycOff_L_shift_of_le {N M mi x : ℕ} (_hmi : mi < N) (hx : x < N) (h : mi ≤ x) :
    cycOff (N + M) (M + mi) (M + x) = x - mi := by
  unfold cycOff
  have h1 : M + x + (N + M) - (M + mi) = x + (N + M) - mi := by omega
  rw [h1]
  have h2 : x + (N + M) - mi = (x - mi) + (N + M) := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cycOff_L_shift_of_gt {N M mi x : ℕ} (hmi : mi < N) (_hx : x < N) (h : x < mi) :
    cycOff (N + M) (M + mi) (M + x) = M + (N - mi + x) := by
  unfold cycOff
  have h1 : M + x + (N + M) - (M + mi) = x + (N + M) - mi := by omega
  rw [h1]
  have h2 : x + (N + M) - mi < N + M := by omega
  have h3 : M + (N - mi + x) = x + (N + M) - mi := by omega
  rw [h3, Nat.mod_eq_of_lt h2]

private lemma outToN_arc {N M oi m k : ℕ} (hN : 0 < N)
    (hoi : oi < N + M) (hm1 : 1 ≤ m) (hmL : m < N + M)
    (hoi_out : oi = 0 ∨ M ≤ oi)
    (hoj_out : (oi + m) % (N + M) = 0 ∨ M ≤ (oi + m) % (N + M))
    (hd : cycOff N (outToN M oi) k <
      cycOff N (outToN M oi) (outToN M ((oi + m) % (N + M))))
    (hk : k < N) :
    cycOff (N + M) oi (M + k) < m := by
  let oj := (oi + m) % (N + M)
  have hojlt : oj < N + M := Nat.mod_lt _ (by omega)
  have hm_cyc : cycOff (N + M) oi oj = m := by
    have h1 : oj = cycPos (N + M) oi m := rfl
    rw [h1]
    exact cycOff_cycPos (by omega) hmL
  have hoj_out' : oj = 0 ∨ M ≤ oj := hoj_out
  have hdj_def : outToN M ((oi + m) % (N + M)) = outToN M oj := rfl
  rw [hdj_def] at hd
  have hoi_cases : oi = 0 ∨ oi = M ∨ M + 1 ≤ oi := by omega
  rcases hoi_cases with h0 | hM | hoi_gt
  · subst oi
    have hmi0 : outToN M 0 = 0 := outToN_of_le (Nat.zero_le M)
    have hdk : cycOff N 0 k = k := cycOff_N_le_of_le hN hk (Nat.zero_le k)
    have hdj : cycOff N 0 (outToN M oj) = outToN M oj :=
      cycOff_N_le_of_le hN (outToN_lt hN hojlt) (Nat.zero_le _)
    rw [hmi0, hdk, hdj] at hd
    have hmj_pos : 0 < outToN M oj := by omega
    have hoj_gt : M < oj := by
      rcases hoj_out' with h0' | hM'
      · rw [h0'] at hmj_pos; simp [outToN] at hmj_pos
      · rcases eq_or_lt_of_le hM' with heq | hlt
        · rw [← heq] at hmj_pos; simp [outToN] at hmj_pos
        · exact hlt
    have hoj_eq : oj = M + outToN M oj := by
      rw [outToN_of_gt hoj_gt]; omega
    have hcyc0 : cycOff (N + M) 0 oj = oj := by
      unfold cycOff
      rw [show oj + (N + M) - 0 = oj + (N + M) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hojlt]
    have hm_eq : m = oj := by
      rw [← hm_cyc, hcyc0]
    have ht : cycOff (N + M) 0 (M + k) = M + k := by
      unfold cycOff
      rw [show M + k + (N + M) - 0 = M + k + (N + M) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : M + k < N + M)]
    rw [ht, hm_eq, hoj_eq]
    omega
  · subst oi
    have hmi0 : outToN M M = 0 := outToN_of_le le_rfl
    have hdk : cycOff N 0 k = k := cycOff_N_le_of_le hN hk (Nat.zero_le k)
    have hdj : cycOff N 0 (outToN M oj) = outToN M oj :=
      cycOff_N_le_of_le hN (outToN_lt hN hojlt) (Nat.zero_le _)
    rw [hmi0, hdk, hdj] at hd
    have hmj_pos : 0 < outToN M oj := by omega
    have hoj_gt : M < oj := by
      rcases hoj_out' with h0' | hM'
      · rw [h0'] at hmj_pos; simp [outToN] at hmj_pos
      · rcases eq_or_lt_of_le hM' with heq | hlt
        · rw [← heq] at hmj_pos; simp [outToN] at hmj_pos
        · exact hlt
    have hoj_eq : oj = M + outToN M oj := by
      rw [outToN_of_gt hoj_gt]; omega
    have hcycM : cycOff (N + M) M oj = oj - M := by
      unfold cycOff
      rw [show oj + (N + M) - M = (oj - M) + (N + M) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hm_eq : m = oj - M := by
      rw [← hm_cyc, hcycM]
    have ht : cycOff (N + M) M (M + k) = k := by
      unfold cycOff
      rw [show M + k + (N + M) - M = k + (N + M) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k < N + M)]
    rw [outToN_of_gt hoj_gt] at hd
    rw [ht, hm_eq]
    exact hd
  · -- M + 1 ≤ oi
    have hmi_eq : outToN M oi = oi - M := outToN_of_gt (by omega)
    have hoi_eq : oi = M + (oi - M) := by omega
    have hoi_pos : 0 < oi - M := by omega
    have hmi_lt : oi - M < N := by omega
    rw [hmi_eq] at hd
    have hoj_cases : oj = 0 ∨ oj = M ∨ M + 1 ≤ oj := by omega
    rcases hoj_cases with hoj0 | hojM | hoj_gt
    · -- oj = 0
      have hmj0 : outToN M oj = 0 := by rw [hoj0]; simp [outToN]
      rw [hmj0] at hd
      rw [hoj0] at hm_cyc
      have hcyc0 : cycOff N (oi - M) 0 = N - (oi - M) := by
        unfold cycOff
        rw [show 0 + N - (oi - M) = N - (oi - M) by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [hcyc0] at hd
      have hm_eq : m = N - (oi - M) := by
        rw [← hm_cyc]
        unfold cycOff
        rw [show 0 + (N + M) - oi = N - (oi - M) by omega,
          Nat.mod_eq_of_lt (by omega)]
      have hle : oi - M ≤ k := by
        by_contra hlt
        have hlt' : k < oi - M := by omega
        have hk_gt : cycOff N (oi - M) k = N - (oi - M) + k :=
          cycOff_N_le_of_gt hmi_lt hk hlt'
        rw [hk_gt] at hd
        omega
      have h := cycOff_L_shift_of_le (N := N) (M := M) (mi := oi - M) (x := k)
        hmi_lt hk hle
      rw [← hoi_eq] at h
      rw [h, hm_eq]
      omega
    · -- oj = M
      have hmj0 : outToN M oj = 0 := by rw [hojM]; simp [outToN]
      rw [hmj0] at hd
      rw [hojM] at hm_cyc
      have hcyc0 : cycOff N (oi - M) 0 = N - (oi - M) := by
        unfold cycOff
        rw [show 0 + N - (oi - M) = N - (oi - M) by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [hcyc0] at hd
      have hm_eq : m = N + M - (oi - M) := by
        rw [← hm_cyc]
        unfold cycOff
        rw [show M + (N + M) - oi = N + M - (oi - M) by omega,
          Nat.mod_eq_of_lt (by omega)]
      have hle : oi - M ≤ k := by
        by_contra hlt
        have hlt' : k < oi - M := by omega
        have hk_gt : cycOff N (oi - M) k = N - (oi - M) + k :=
          cycOff_N_le_of_gt hmi_lt hk hlt'
        rw [hk_gt] at hd
        omega
      have h := cycOff_L_shift_of_le (N := N) (M := M) (mi := oi - M) (x := k)
        hmi_lt hk hle
      rw [← hoi_eq] at h
      rw [h, hm_eq]
      omega
    · -- oj ≥ M + 1
      have hmj_eq : outToN M oj = oj - M := outToN_of_gt (by omega)
      have hmj_lt : oj - M < N := by omega
      have hoj_eq : oj = M + (oj - M) := by omega
      rw [hmj_eq] at hd
      rw [hoj_eq] at hm_cyc
      have hneq : oi - M ≠ oj - M := by
        intro hEq
        rw [← hEq] at hd
        have h0 : cycOff N (oi - M) (oi - M) = 0 := by
          rw [cycOff_N_le_of_le hmi_lt hmi_lt le_rfl]
          omega
        rw [h0] at hd
        omega
      have hcyc_le_total : oi - M ≤ k ∨ k < oi - M := by omega
      rcases hcyc_le_total with hik | hki
      · have hk_formula : cycOff N (oi - M) k = k - (oi - M) :=
          cycOff_N_le_of_le hmi_lt hk hik
        rw [hk_formula] at hd
        have ht := cycOff_L_shift_of_le (N := N) (M := M) (mi := oi - M) (x := k)
          hmi_lt hk hik
        rw [← hoi_eq] at ht
        rw [ht]
        rcases le_total (oi - M) (oj - M) with hij | hji
        · have h1 := cycOff_L_shift_of_le (N := N) (M := M) (mi := oi - M) (x := oj - M)
            hmi_lt hmj_lt hij
          rw [← hoi_eq] at h1
          rw [h1] at hm_cyc
          rw [cycOff_N_le_of_le hmi_lt hmj_lt hij] at hd
          omega
        · have hji' : oj - M < oi - M := by omega
          have h1 := cycOff_L_shift_of_gt (N := N) (M := M) (mi := oi - M) (x := oj - M)
            hmi_lt hmj_lt hji'
          rw [← hoi_eq] at h1
          rw [h1] at hm_cyc
          rw [cycOff_N_le_of_gt hmi_lt hmj_lt hji'] at hd
          omega
      · have hk_formula : cycOff N (oi - M) k = N - (oi - M) + k :=
          cycOff_N_le_of_gt hmi_lt hk hki
        rw [hk_formula] at hd
        have ht := cycOff_L_shift_of_gt (N := N) (M := M) (mi := oi - M) (x := k)
          hmi_lt hk hki
        rw [← hoi_eq] at ht
        rw [ht]
        rcases le_total (oi - M) (oj - M) with hij | hji
        · have h1 := cycOff_L_shift_of_le (N := N) (M := M) (mi := oi - M) (x := oj - M)
            hmi_lt hmj_lt hij
          rw [← hoi_eq] at h1
          rw [h1] at hm_cyc
          rw [cycOff_N_le_of_le hmi_lt hmj_lt hij] at hd
          omega
        · have hji' : oj - M < oi - M := by omega
          have h1 := cycOff_L_shift_of_gt (N := N) (M := M) (mi := oi - M) (x := oj - M)
            hmi_lt hmj_lt hji'
          rw [← hoi_eq] at h1
          rw [h1] at hm_cyc
          rw [cycOff_N_le_of_gt hmi_lt hmj_lt hji'] at hd
          omega

private lemma c_cycPos_M {a M N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c (N + M) ℓ) (ha : a ≤ N) (hb : c a = c (a + M)) :
    c (cycPos (N + M) a M) = c a := by
  unfold cycPos
  by_cases hlt : a + M < N + M
  · rw [Nat.mod_eq_of_lt hlt, hb]
  · have heq : a + M = N + M := by omega
    have haN : a = N := by omega
    have hb' : c N = c (N + M) := by simpa [haN, heq] using hb
    rw [heq, Nat.mod_self, haN]
    exact (hb'.trans h.last).symm

private lemma c_cycPos_skipBlock {a M N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c (N + M) ℓ) (ha : a ≤ N) (hb : c a = c (a + M))
    {m : ℕ} (hm : m < N) :
    c (cycPos (N + M) a (m + M)) = c (skipBlock a M (cycPos N a m)) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hleft : cycPos (N + M) a (0 + M) = cycPos (N + M) a M := by rw [zero_add]
    rw [hleft, c_cycPos_M h ha hb]
    unfold cycPos
    rw [add_zero]
    exact (c_skipBlock_mod_a h ha hb).symm
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    unfold cycPos
    by_cases hlt : a + m < N
    · have hp : (a + m) % N = a + m := Nat.mod_eq_of_lt hlt
      have hq : (a + (m + M)) % (N + M) = a + m + M := by
        rw [Nat.mod_eq_of_lt (by omega : a + (m + M) < N + M)]
        omega
      rw [hq, hp]
      have hne : ¬ a + m ≤ a := by omega
      rw [skipBlock_of_gt hne]
    · have hmod : (a + m) % N = a + m - N := by
        have hsplit : a + m = (a + m - N) + N := by omega
        calc
          (a + m) % N = ((a + m - N) + N) % N := congrArg (fun x => x % N) hsplit
          _ = a + m - N := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hq : (a + (m + M)) % (N + M) = a + m - N := by
        have hsplit : a + (m + M) = (a + m - N) + (N + M) := by omega
        calc
          (a + (m + M)) % (N + M) = ((a + m - N) + (N + M)) % (N + M) :=
            congrArg (fun x => x % (N + M)) hsplit
          _ = a + m - N := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hq, hmod]
      have hle : a + m - N ≤ a := by omega
      rw [skipBlock_of_le hle]

private lemma label_cycPos_M {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i))) :
    ℓ (c (cycPos (N + M) a M)) = ℓ₀ (c₀ (cycPos N a 0)) := by
  have h1 : ℓ₀ (c₀ a) = ℓ (c a) := by rw [hℓ a ha, skipBlock_a]
  rw [c_cycPos_M h ha hb, c_cycPos_zero h₀ ha, h1]

private lemma label_cycPos_zero {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (ha : a ≤ N)
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i))) :
    ℓ (c (cycPos (N + M) a 0)) = ℓ₀ (c₀ (cycPos N a 0)) := by
  have h1 : cycPos (N + M) a 0 = a % (N + M) := by simp [cycPos]
  have h2 : ℓ₀ (c₀ a) = ℓ (c a) := by rw [hℓ a ha, skipBlock_a]
  rw [h1, c_mod_self_a h ha, c_cycPos_zero h₀ ha, h2]

private lemma label_cycPos_M_add {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    (h : IsLabelledContour c (N + M) ℓ) (ha : a ≤ N) (hb : c a = c (a + M))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i))) {m : ℕ} (hm : m < N) :
    ℓ (c (cycPos (N + M) a (m + M))) = ℓ₀ (c₀ (cycPos N a m)) := by
  rw [c_cycPos_skipBlock h ha hb hm]
  exact (hℓ (cycPos N a m) (Nat.le_of_lt (cycPos_lt (by omega)))).symm

private lemma eq_ca_of_mem_block_and_outside {a M N : ℕ} {ℓ : V → ℤ}
    (h : IsLabelledContour c (N + M) ℓ) (ha : a ≤ N) (hb : c a = c (a + M))
    {p i : ℕ} (hp1 : a < p) (hp2 : p < a + M) (hi : i ≤ N)
    (heq : c p = c (skipBlock a M i)) : c p = c a := by
  by_cases hle : i ≤ a
  · have hqi : skipBlock a M i = i := skipBlock_of_le hle
    rw [hqi] at heq
    by_cases hia : i = a
    · rw [hia] at heq
      exact heq
    · have hlt : i < a := by omega
      have h1 := h.eq_of_lt i p a (a + M) hlt hp1 hp2 (by omega) heq.symm hb
      rw [heq]
      exact h1
  · have hqi : skipBlock a M i = i + M := skipBlock_of_gt hle
    rw [hqi] at heq
    have h1 := h.eq_of_lt a (a + M) p (i + M) hp1 hp2 (by omega) (by omega) hb heq
    exact h1.symm

private noncomputable def blockProj (c : ℕ → V) (c₀ : ℕ → V₀) (N M a : ℕ)
    (ℓ : V → ℤ) (ℓ₀ : V₀ → ℤ) (_h₀ : IsLabelledContour c₀ N ℓ₀)
    (_hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j)) :
    Option V → Option V₀
  | none => none
  | some v =>
    if h : ∃ i ≤ N, c (skipBlock a M i) = v then
      some (c₀ (Classical.choose h))
    else
      cycK c₀ N a ℓ₀ (min (ℓ v) (ℓ (c a)))

private lemma blockProj_some_eq {a M N : ℕ} {ℓ₀ : V₀ → ℤ}
    (_h₀ : IsLabelledContour c₀ N ℓ₀)
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    {v : V} (h : ∃ i ≤ N, c (skipBlock a M i) = v)
    {j : ℕ} (hj : j ≤ N) (hvj : c (skipBlock a M j) = v) :
    c₀ (Classical.choose h) = c₀ j := by
  have hch : Classical.choose h ≤ N := (Classical.choose_spec h).1
  have hchv : c (skipBlock a M (Classical.choose h)) = v := (Classical.choose_spec h).2
  exact (hcc _ hch j hj).2 (by rw [hchv, hvj])

private lemma blockProj_of_mem {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    {i : ℕ} (hi : i ≤ N) :
    blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (skipBlock a M i))) = some (c₀ i) := by
  change (if hcond : ∃ j ≤ N, c (skipBlock a M j) = c (skipBlock a M i) then
      some (c₀ (Classical.choose hcond)) else
      cycK c₀ N a ℓ₀ (min (ℓ (c (skipBlock a M i))) (ℓ (c a)))) = some (c₀ i)
  have hmem : ∃ j ≤ N, c (skipBlock a M j) = c (skipBlock a M i) := ⟨i, hi, rfl⟩
  by_cases hcond : ∃ j ≤ N, c (skipBlock a M j) = c (skipBlock a M i)
  · rw [dite_eq_left hcond]
    congr 1
    exact blockProj_some_eq h₀ hcc hcond hi rfl
  · rw [dite_eq_right hcond]
    exact (hcond hmem).elim

private lemma blockProj_outside {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {off : ℕ} (hoff : off < N + M) (hout : off = 0 ∨ M ≤ off) :
    blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a off))) =
      some (c₀ (cycPos N a (outToN M off))) ∧
    ℓ (c (cycPos (N + M) a off)) = ℓ₀ (c₀ (cycPos N a (outToN M off))) := by
  constructor
  · by_cases hleM : off ≤ M
    · have hzero : outToN M off = 0 := outToN_of_le hleM
      rw [hzero]
      have hpa : a % N ≤ N := (Nat.mod_lt a hN).le
      have hvertex : c (cycPos (N + M) a off) = c (skipBlock a M (a % N)) := by
        rcases hout with h0 | hM
        · rw [h0]
          have h1 : cycPos (N + M) a 0 = a % (N + M) := by simp [cycPos]
          rw [h1, c_mod_self_a h ha]
          exact (c_skipBlock_mod_a h ha hb).symm
        · have hoM : off = M := by omega
          rw [hoM, c_cycPos_M h ha hb]
          exact (c_skipBlock_mod_a h ha hb).symm
      rw [hvertex]
      have := blockProj_of_mem (c := c) (c₀ := c₀) (N := N) (M := M) (a := a)
        (ℓ := ℓ) (ℓ₀ := ℓ₀) h₀ hcc hpa
      simpa [cycPos] using this
    · have hgt : M < off := by omega
      let m := off - M
      have hm : m < N := by omega
      have hoffeq : off = m + M := by omega
      have houtN : outToN M off = m := outToN_of_gt hgt
      rw [houtN, hoffeq]
      rw [c_cycPos_skipBlock h ha hb hm]
      exact blockProj_of_mem (c := c) (c₀ := c₀) (N := N) (M := M) (a := a)
        (ℓ := ℓ) (ℓ₀ := ℓ₀) h₀ hcc (Nat.le_of_lt (cycPos_lt hN))
  · by_cases hleM : off ≤ M
    · have hzero : outToN M off = 0 := outToN_of_le hleM
      rw [hzero]
      rcases hout with h0 | hM
      · rw [h0]
        exact label_cycPos_zero h h₀ ha hℓ
      · have hoM : off = M := by omega
        rw [hoM]
        exact label_cycPos_M h h₀ ha hb hℓ
    · have hgt : M < off := by omega
      let m := off - M
      have hm : m < N := by omega
      have houtN : outToN M off = m := outToN_of_gt hgt
      have hoffeq : off = m + M := by omega
      rw [houtN, hoffeq]
      exact label_cycPos_M_add h ha hb hℓ hm

private lemma blockProj_block {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {off : ℕ} (hoffM : off ≤ M) :
    blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a off))) =
      cycK c₀ N a ℓ₀ (min (ℓ (c (cycPos (N + M) a off))) (ℓ (c a))) := by
  by_cases hout : off = 0 ∨ off = M
  · have hlab : ℓ (c (cycPos (N + M) a off)) = ℓ (c a) := by
      rcases hout with h0 | hM
      · rw [h0]
        have h1 : cycPos (N + M) a 0 = a % (N + M) := by simp [cycPos]
        rw [h1, c_mod_self_a h ha]
      · rw [hM, c_cycPos_M h ha hb]
    have hout' : off = 0 ∨ M ≤ off := by omega
    have hoff : off < N + M := by omega
    have hpb := (blockProj_outside h h₀ ha hb hcc hℓ hN hoff hout').1
    rw [outToN_of_le hoffM] at hpb
    have hla : ℓ₀ (c₀ a) = ℓ (c a) := by rw [hℓ a ha, skipBlock_a]
    have hk : cycK c₀ N a ℓ₀ (ℓ (c a)) = some (c₀ (cycPos N a 0)) := by
      rw [← hla, cycK_self h₀ hN ha, c_cycPos_zero h₀ ha]
    rw [hlab, min_self, hpb, ← hk]
  · have hoff_gt : 0 < off := by omega
    have hoff_lt : off < M := by omega
    change (if hcond : ∃ i ≤ N, c (skipBlock a M i) = c (cycPos (N + M) a off) then
        some (c₀ (Classical.choose hcond)) else
        cycK c₀ N a ℓ₀ (min (ℓ (c (cycPos (N + M) a off))) (ℓ (c a)))) =
      cycK c₀ N a ℓ₀ (min (ℓ (c (cycPos (N + M) a off))) (ℓ (c a)))
    by_cases hcond : ∃ i ≤ N, c (skipBlock a M i) = c (cycPos (N + M) a off)
    · rw [dite_eq_left hcond]
      have hch : Classical.choose hcond ≤ N := (Classical.choose_spec hcond).1
      have hchv : c (skipBlock a M (Classical.choose hcond)) =
          c (cycPos (N + M) a off) := (Classical.choose_spec hcond).2
      have hp : cycPos (N + M) a off = a + off := by
        unfold cycPos
        exact Nat.mod_eq_of_lt (by omega)
      have hp1 : a < cycPos (N + M) a off := by omega
      have hp2 : cycPos (N + M) a off < a + M := by omega
      have hvca : c (cycPos (N + M) a off) = c a :=
        eq_ca_of_mem_block_and_outside h ha hb hp1 hp2 hch hchv.symm
      have hskip : c (skipBlock a M (Classical.choose hcond)) = c (skipBlock a M a) := by
        rw [hchv, hvca, skipBlock_a]
      have hceq : c₀ (Classical.choose hcond) = c₀ a :=
        (hcc _ hch a ha).2 hskip
      have hla : ℓ₀ (c₀ a) = ℓ (c a) := by rw [hℓ a ha, skipBlock_a]
      have hrhs : cycK c₀ N a ℓ₀ (min (ℓ (c (cycPos (N + M) a off))) (ℓ (c a))) =
          some (c₀ a) := by
        rw [hvca, min_self, ← hla, cycK_self h₀ hN ha]
      rw [hrhs, hceq]
    · rw [dite_eq_right hcond]

private lemma target_of_cycK {N a : ℕ} {ℓ₀ : V₀ → ℤ}
    (h₀ : IsLabelledContour c₀ N ℓ₀) (hN : 0 < N) (ha : a ≤ N)
    {u : ℕ} (hu : u < N) {x : ℤ} (hx : x = ℓ₀ (c₀ (cycPos N a u)))
    (hx0 : x ≤ ℓ₀ (c₀ (cycPos N a 0)))
    (htail : ∀ k, u ≤ k → k < N → x ≤ ℓ₀ (c₀ (cycPos N a k))) :
    IsCyclicTarget c₀ N ℓ₀ (cycPos N a u) (cycK c₀ N a ℓ₀ (x - 1)) := by
  by_cases hnone : cycK c₀ N a ℓ₀ (x - 1) = none
  · rw [hnone]
    intro v
    have hfor : ∀ k < N, x - 1 < ℓ₀ (c₀ (cycPos N a k)) :=
      (cycK_eq_none_iff c₀ N a ℓ₀ (x - 1)).1 hnone
    obtain ⟨p, hp, rfl⟩ := h₀.exists_eq_lt hN v
    have hp_eq : p = cycPos N a (cycOff N a p) := (cycPos_cycOff ha hp).symm
    rw [← hx, hp_eq]
    have := hfor (cycOff N a p) (cycOff_lt hN)
    omega
  · cases hk : cycK c₀ N a ℓ₀ (x - 1) with
    | none => exact absurd hk hnone
    | some v =>
      obtain ⟨m₁, hm₁N, hvm, hle, hmin⟩ := cycK_some_spec c₀ N a ℓ₀ (x - 1) hk
      have hlabm₁ : ℓ₀ (c₀ (cycPos N a m₁)) = x - 1 := by
        rw [← hvm]
        exact cycK_label_eq h₀ hN ha (by omega) hk
      have hm₁_pos : 0 < m₁ := by
        by_contra h0
        have hm0 : m₁ = 0 := by omega
        rw [hm0] at hlabm₁
        omega
      have hm₁_ne_u : m₁ ≠ u := by
        intro hEq
        rw [hEq] at hlabm₁
        omega
      rcases lt_or_gt_of_ne hm₁_ne_u with hm₁_lt_u | hu_lt_m₁
      · -- m₁ < u: wrap
        let d := N - u + m₁
        have hd1 : 1 ≤ d := by omega
        have hdN : d < N := by omega
        refine ⟨d, Finset.mem_Icc.mpr ⟨hd1, by omega⟩, ?_, ?_, ?_⟩
        · have hcyc : (cycPos N a u + d) % N = cycPos N a m₁ := by
            have h1 := cycPos_cycOff_add' (K := N) (a := a) (m := u) (k := d) ha hu
            have hud : (u + d) % N = m₁ := by
              rw [show u + d = m₁ + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm₁N]
            rw [hud] at h1
            exact h1.symm
          rw [hcyc]
          exact hvm.symm
        · rw [hvm, hlabm₁, ← hx]
        · intro k hk
          have hkN : k < N := by omega
          have hcyc_k : (cycPos N a u + k) % N = cycPos N a ((u + k) % N) := by
            have h1 := cycPos_cycOff_add' (K := N) (a := a) (m := u) (k := k) ha hu
            exact h1.symm
          rw [hcyc_k]
          have huk : u + k < m₁ + N := by omega
          by_cases hlt : u + k < N
          · rw [← hx, Nat.mod_eq_of_lt hlt]
            exact htail (u + k) (by omega) hlt
          · have hmod : (u + k) % N = u + k - N := by
              have hsplit : u + k = (u + k - N) + N := by omega
              calc
                (u + k) % N = ((u + k - N) + N) % N :=
                  congrArg (fun z => z % N) hsplit
                _ = u + k - N := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            have hltm : u + k - N < m₁ := by omega
            have hge := hmin (u + k - N) hltm
            rw [← hx]
            omega
      · -- u < m₁: no wrap
        let d := m₁ - u
        have hd1 : 1 ≤ d := by omega
        have hdN : d < N := by omega
        refine ⟨d, Finset.mem_Icc.mpr ⟨hd1, by omega⟩, ?_, ?_, ?_⟩
        · have hcyc : (cycPos N a u + d) % N = cycPos N a m₁ := by
            have h1 := cycPos_cycOff_add' (K := N) (a := a) (m := u) (k := d) ha hu
            have hud : (u + d) % N = m₁ := by
              rw [show u + d = m₁ by omega, Nat.mod_eq_of_lt hm₁N]
            rw [hud] at h1
            exact h1.symm
          rw [hcyc]
          exact hvm.symm
        · rw [hvm, hlabm₁, ← hx]
        · intro k hk
          have hkN : k < N := by omega
          have hcyc_k : (cycPos N a u + k) % N = cycPos N a ((u + k) % N) := by
            have h1 := cycPos_cycOff_add' (K := N) (a := a) (m := u) (k := k) ha hu
            exact h1.symm
          rw [hcyc_k]
          have huk : u + k < N := by omega
          rw [Nat.mod_eq_of_lt huk]
          have hge := hmin (u + k) (by omega)
          rw [← hx]
          omega

private lemma exists_zero_on_arc {L M o m : ℕ} (_hM : M ≤ L) (ho : o < L)
    (hm1 : 1 ≤ m) (_hmL : m < L)
    (hout : o = 0 ∨ M ≤ o)
    (htin : 0 < (o + m) % L ∧ (o + m) % L < M) :
    ∃ t₀ < m, (o + t₀) % L = 0 := by
  rcases hout with rfl | hge
  · exact ⟨0, hm1, by simp⟩
  · have hLlt : L - o < m := by
      by_contra hnot
      have hml : m ≤ L - o := by omega
      have hle : o + m ≤ L := by omega
      rcases lt_or_eq_of_le hle with hlt | hEq
      · have hm : (o + m) % L = o + m := Nat.mod_eq_of_lt hlt
        rw [hm] at htin
        omega
      · have hz : (o + m) % L = 0 := by rw [hEq, Nat.mod_self]
        omega
    refine ⟨L - o, hLlt, ?_⟩
    rw [show o + (L - o) = L by omega, Nat.mod_self]

private lemma adj_blockProj_some_out_out {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    {G₀ : SimpleGraph (Option V₀)}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {o m : ℕ} (ho : o < N + M) (hm1 : 1 ≤ m) (hmL : m < N + M)
    (hout_o : o = 0 ∨ M ≤ o)
    (hout_t : (o + m) % (N + M) = 0 ∨ M ≤ (o + m) % (N + M))
    (hmin : ∀ k < m, ℓ (c (cycPos (N + M) a o)) ≤
      ℓ (c (cycPos (N + M) a ((o + k) % (N + M)))))
    (hlab : ℓ (c (cycPos (N + M) a ((o + m) % (N + M)))) =
      ℓ (c (cycPos (N + M) a o)) - 1) :
    blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
      blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a ((o + m) % (N + M))))) ∨
    G₀.Adj (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))))
      (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a ((o + m) % (N + M)))))) := by
  let t := (o + m) % (N + M)
  have ht_lt : t < N + M := Nat.mod_lt _ (by omega)
  have hp_o := blockProj_outside h h₀ ha hb hcc hℓ hN ho hout_o
  have hp_t := blockProj_outside h h₀ ha hb hcc hℓ hN ht_lt hout_t
  have hul : outToN M o < N := outToN_lt hN ho
  have hvl : outToN M t < N := outToN_lt hN ht_lt
  have hne : outToN M o ≠ outToN M t := by
    intro hEq
    have h1 : ℓ (c (cycPos (N + M) a o)) = ℓ (c (cycPos (N + M) a t)) := by
      rw [hp_o.2, hp_t.2, hEq]
    have hlab' : ℓ (c (cycPos (N + M) a t)) = ℓ (c (cycPos (N + M) a o)) - 1 := hlab
    omega
  let d := cycOff N (outToN M o) (outToN M t)
  have hd_lt : d < N := cycOff_lt hN
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hv : cycPos N (outToN M o) d = outToN M t :=
      cycPos_cycOff (by omega) hvl
    rw [hd0] at hv
    have hu : cycPos N (outToN M o) 0 = outToN M o := by
      unfold cycPos
      rw [add_zero, Nat.mod_eq_of_lt hul]
    rw [hu] at hv
    exact hne hv
  have hT : IsCyclicTarget c₀ N ℓ₀ (cycPos N a (outToN M o))
      (some (c₀ (cycPos N a (outToN M t)))) := by
    refine ⟨d, Finset.mem_Icc.mpr ⟨hd1, by omega⟩, ?_, ?_, ?_⟩
    · have hcyc : (cycPos N a (outToN M o) + d) % N =
          cycPos N a (outToN M t) := by
        have h1 := cycPos_cycOff_add' (K := N) (a := a) (m := outToN M o) (k := d)
          ha hul
        have huv : (outToN M o + d) % N = outToN M t :=
          cycPos_cycOff (by omega) hvl
        rw [huv] at h1
        exact h1.symm
      rw [hcyc]
    · rw [← hp_t.2, ← hp_o.2, hlab]
    · intro k hk
      have hkN : k < N := by omega
      have hcyc_k : (cycPos N a (outToN M o) + k) % N =
          cycPos N a ((outToN M o + k) % N) := by
        have h1 := cycPos_cycOff_add' (K := N) (a := a) (m := outToN M o) (k := k)
          ha hul
        exact h1.symm
      rw [hcyc_k]
      have hmk_lt : (outToN M o + k) % N < N := Nat.mod_lt _ hN
      have hcyc_off : cycOff N (outToN M o) ((outToN M o + k) % N) = k := by
        have h1 := cycOff_cycPos (K := N) (a := outToN M o) (m := k) (by omega) hkN
        simpa [cycPos] using h1
      have hd_lt' : cycOff N (outToN M o) ((outToN M o + k) % N) <
          cycOff N (outToN M o) (outToN M ((o + m) % (N + M))) := by
        rw [hcyc_off]
        exact hk
      have ht0 := outToN_arc (N := N) (M := M) (oi := o) (m := m)
        (k := (outToN M o + k) % N) hN ho hm1 hmL hout_o hout_t hd_lt' hmk_lt
      let t0 := cycOff (N + M) o (M + ((outToN M o + k) % N))
      have ht0_lt : t0 < m := ht0
      have hmod_t0 : (o + t0) % (N + M) = M + (outToN M o + k) % N := by
        have h1 := cycPos_cycOff (K := N + M) (a := o)
          (p := M + (outToN M o + k) % N) (by omega) (by omega)
        simpa [t0, cycPos] using h1
      have hle := hmin t0 ht0_lt
      rw [hmod_t0, show M + (outToN M o + k) % N = (outToN M o + k) % N + M by omega] at hle
      have hlabel := label_cycPos_M_add h ha hb hℓ hmk_lt
      rw [hlabel] at hle
      rw [hp_o.2] at hle
      exact hle
  have hadj : G₀.Adj (some (c₀ (cycPos N a (outToN M o))))
      (some (c₀ (cycPos N a (outToN M t)))) :=
    (hG₀ _ _).2 ⟨cycPos N a (outToN M o),
      cycPos_lt (K := N) (a := a) (m := outToN M o) hN,
      Or.inl ⟨rfl, hT⟩⟩
  rw [hp_o.1, hp_t.1]
  exact Or.inr hadj

private lemma adj_blockProj_some_out_in {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    {G₀ : SimpleGraph (Option V₀)}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {o m : ℕ} (ho : o < N + M) (hm1 : 1 ≤ m) (hmL : m < N + M)
    (hout_o : o = 0 ∨ M ≤ o)
    (htin : 0 < (o + m) % (N + M) ∧ (o + m) % (N + M) < M)
    (hmin : ∀ k < m, ℓ (c (cycPos (N + M) a o)) ≤
      ℓ (c (cycPos (N + M) a ((o + k) % (N + M)))))
    (hlab : ℓ (c (cycPos (N + M) a ((o + m) % (N + M)))) =
      ℓ (c (cycPos (N + M) a o)) - 1) :
    blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
      blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a ((o + m) % (N + M))))) ∨
    G₀.Adj (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))))
      (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a ((o + m) % (N + M)))))) := by
  let t := (o + m) % (N + M)
  have ht_lt : t < N + M := Nat.mod_lt _ (by omega)
  have ht_le_M : t ≤ M := by omega
  have hp_o := blockProj_outside h h₀ ha hb hcc hℓ hN ho hout_o
  have hp_t := blockProj_block h h₀ ha hb hcc hℓ hN ht_le_M
  have hz := exists_zero_on_arc (L := N + M) (M := M) (o := o) (m := m)
    (by omega) ho hm1 hmL hout_o ⟨htin.1, htin.2⟩
  obtain ⟨t₀, ht₀_lt, ht₀_eq⟩ := hz
  have hle0 : ℓ (c (cycPos (N + M) a o)) ≤ ℓ (c (cycPos (N + M) a 0)) := by
    have h1 := hmin t₀ ht₀_lt
    rwa [ht₀_eq] at h1
  have hla0 : ℓ (c (cycPos (N + M) a 0)) = ℓ (c a) := by
    rw [show cycPos (N + M) a 0 = a % (N + M) by simp [cycPos], c_mod_self_a h ha]
  have hnorm : min (ℓ (c (cycPos (N + M) a t))) (ℓ (c a)) =
      ℓ (c (cycPos (N + M) a o)) - 1 := by
    have hlab' : ℓ (c (cycPos (N + M) a t)) = ℓ (c (cycPos (N + M) a o)) - 1 := hlab
    rw [hlab']
    exact min_eq_left (by rw [← hla0]; omega)
  have hpt_eq : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc
      (some (c (cycPos (N + M) a t))) =
      cycK c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o)) - 1) := by
    rw [hp_t, hnorm]
  have hul : outToN M o < N := outToN_lt hN ho
  have hx0 : ℓ (c (cycPos (N + M) a o)) ≤ ℓ₀ (c₀ (cycPos N a 0)) := by
    rwa [label_cycPos_zero h h₀ ha hℓ] at hle0
  by_cases hu0 : outToN M o = 0
  · -- u = 0
    -- φ_o = cycK ... (Λ o)
    have hp_o1 : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
        some (c₀ (cycPos N a 0)) := by rw [hp_o.1, hu0]
    have hp_o2 : ℓ (c (cycPos (N + M) a o)) = ℓ₀ (c₀ (cycPos N a 0)) := by
      rw [hp_o.2, hu0]
    have hφo : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
        cycK c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o))) := by
      rw [hp_o1, hp_o2, c_cycPos_zero h₀ ha]
      have hk := cycK_self (c := c₀) (N := N) (a := a) (ℓ := ℓ₀) h₀ hN ha
      rw [← hk]
    have hcycK := cycK_adj_or_both_none (c := c₀) (N := N) (a := a) (ℓ := ℓ₀)
      (G := G₀) h₀ hN ha hG₀ (x := ℓ (c (cycPos (N + M) a o))) hx0
    rcases hcycK with hadj | hboth
    · rw [hφo, hpt_eq]
      exact Or.inr hadj
    · rw [hφo, hpt_eq, hboth.1, hboth.2]
      exact Or.inl rfl
  · -- u > 0
    have hu_gt : 0 < outToN M o := by omega
    have ho_gtM : M < o := by
      rcases lt_or_ge M o with hlt | hge
      · exact hlt
      · have hle : o ≤ M := by omega
        have hz : outToN M o = 0 := outToN_of_le hle
        omega
    have ho_eq : o = M + outToN M o := by
      rw [outToN_of_gt ho_gtM]
      omega
    have htail : ∀ k, outToN M o ≤ k → k < N →
        ℓ (c (cycPos (N + M) a o)) ≤ ℓ₀ (c₀ (cycPos N a k)) := by
      intro k huk hkN
      have hm_eq : m = t + N - outToN M o := by
        have hgeL : o + m ≥ N + M := by
          by_contra hlt
          have hlt' : o + m < N + M := by omega
          have hmod : t = o + m := by
            unfold t
            exact Nat.mod_eq_of_lt hlt'
          omega
        have hsub : t = o + m - (N + M) := by
          unfold t
          have hlt2 : o + m - (N + M) < N + M := by omega
          have hsplit : o + m = (o + m - (N + M)) + (N + M) := by omega
          calc
            (o + m) % (N + M) = ((o + m - (N + M)) + (N + M)) % (N + M) :=
              congrArg (fun z => z % (N + M)) hsplit
            _ = o + m - (N + M) := by
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        omega
      have htk : k - outToN M o < m := by omega
      have hmod_k : (o + (k - outToN M o)) % (N + M) = M + k := by
        have h1 : o + (k - outToN M o) = M + k := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega : M + k < N + M)]
      have hle := hmin (k - outToN M o) htk
      rw [hmod_k] at hle
      have hlabel := label_cycPos_M_add h ha hb hℓ hkN
      rw [show M + k = k + M by omega, hlabel] at hle
      exact hle
    have hT : IsCyclicTarget c₀ N ℓ₀ (cycPos N a (outToN M o))
        (cycK c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o)) - 1)) :=
      target_of_cycK h₀ hN ha hul hp_o.2 hx0 htail
    have hadj : G₀.Adj (some (c₀ (cycPos N a (outToN M o))))
        (cycK c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o)) - 1)) :=
      (hG₀ _ _).2 ⟨cycPos N a (outToN M o),
        cycPos_lt (K := N) (a := a) (m := outToN M o) hN, Or.inl ⟨rfl, hT⟩⟩
    rw [hp_o.1, hpt_eq]
    exact Or.inr hadj

private lemma adj_blockProj_some_in_out {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    {G₀ : SimpleGraph (Option V₀)}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {o m : ℕ} (ho : o < N + M) (hm1 : 1 ≤ m) (hmL : m < N + M)
    (hin_o : 0 < o ∧ o < M)
    (hout_t : (o + m) % (N + M) = 0 ∨ M ≤ (o + m) % (N + M))
    (hmin : ∀ k < m, ℓ (c (cycPos (N + M) a o)) ≤
      ℓ (c (cycPos (N + M) a ((o + k) % (N + M)))))
    (hlab : ℓ (c (cycPos (N + M) a ((o + m) % (N + M)))) =
      ℓ (c (cycPos (N + M) a o)) - 1) :
    blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
      blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a ((o + m) % (N + M))))) ∨
    G₀.Adj (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))))
      (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a ((o + m) % (N + M)))))) := by
  let t := (o + m) % (N + M)
  have ht_lt : t < N + M := Nat.mod_lt _ (by omega)
  have ho_le_M : o ≤ M := by omega
  have hp_o := blockProj_block h h₀ ha hb hcc hℓ hN ho_le_M
  have hp_t := blockProj_outside h h₀ ha hb hcc hℓ hN ht_lt hout_t
  have hla0 : ℓ (c (cycPos (N + M) a 0)) = ℓ (c a) := by
    rw [show cycPos (N + M) a 0 = a % (N + M) by simp [cycPos], c_mod_self_a h ha]
  have hlM : ℓ (c (cycPos (N + M) a M)) = ℓ (c a) := by
    rw [c_cycPos_M h ha hb]
  by_cases ht0M : t = 0 ∨ t = M
  · -- images equal
    have hlabt : ℓ (c (cycPos (N + M) a t)) = ℓ (c a) := by
      rcases ht0M with h0 | hM
      · rw [h0]; exact hla0
      · rw [hM]; exact hlM
    have htcont : outToN M t = 0 := by
      rcases ht0M with h0 | hM
      · rw [h0]; exact outToN_of_le (Nat.zero_le M)
      · rw [hM]; exact outToN_of_le le_rfl
    have hmin_eq : min (ℓ (c (cycPos (N + M) a o))) (ℓ (c a)) = ℓ (c a) := by
      have hlab' : ℓ (c (cycPos (N + M) a t)) = ℓ (c (cycPos (N + M) a o)) - 1 := hlab
      rw [hlabt] at hlab'
      rw [min_eq_right (by omega)]
    have hφt : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a t))) =
        some (c₀ (cycPos N a 0)) := by
      rw [hp_t.1, htcont]
    have hφo : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
        some (c₀ (cycPos N a 0)) := by
      rw [hp_o, hmin_eq]
      have hla : ℓ₀ (c₀ a) = ℓ (c a) := by rw [hℓ a ha, skipBlock_a]
      have hk := cycK_self (c := c₀) (N := N) (a := a) (ℓ := ℓ₀) h₀ hN ha
      rw [← hla, hk, c_cycPos_zero h₀ ha]
    rw [hφo, hφt]
    exact Or.inl rfl
  · -- t > M
    have ht_gt : M < t := by
      rcases lt_or_ge M t with hlt | hge
      · exact hlt
      · exfalso; apply ht0M
        have : t = M := by omega
        exact Or.inr this
    have htm : t - M = outToN M t := (outToN_of_gt ht_gt).symm
    -- arc to t has m = t - o
    have harc : m = t - o := by
      have hltL : o + m < N + M := by
        by_contra hge
        have hge' : o + m ≥ N + M := by omega
        have hsub : t = o + m - (N + M) := by
          unfold t
          have hlt2 : o + m - (N + M) < N + M := by omega
          have hsplit : o + m = (o + m - (N + M)) + (N + M) := by omega
          calc
            (o + m) % (N + M) = ((o + m - (N + M)) + (N + M)) % (N + M) :=
              congrArg (fun z => z % (N + M)) hsplit
            _ = o + m - (N + M) := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        omega
      have ht_eq : t = o + m := by
        unfold t
        exact Nat.mod_eq_of_lt hltL
      omega
    -- Λ o ≤ ℓ(c a) via offset M in arc
    have hle0 : ℓ (c (cycPos (N + M) a o)) ≤ ℓ (c a) := by
      have htM_lt : M - o < m := by omega
      have hmodM : (o + (M - o)) % (N + M) = M := by
        rw [show o + (M - o) = M by omega, Nat.mod_eq_of_lt (by omega : M < N + M)]
      have hle := hmin (M - o) htM_lt
      rw [hmodM, hlM] at hle
      exact hle
    have hmin_o : min (ℓ (c (cycPos (N + M) a o))) (ℓ (c a)) =
        ℓ (c (cycPos (N + M) a o)) := min_eq_left hle0
    -- φ_t = cycK ... (Λ o - 1)
    have hφt : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a t))) =
        cycK c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o)) - 1) := by
      rw [hp_t.1]
      have hlabt : ℓ (c (cycPos (N + M) a t)) = ℓ (c (cycPos (N + M) a o)) - 1 := hlab
      rw [← hlabt, hp_t.2]
      symm
      refine cycK_eq_some_of_first (c := c₀) (N := N) (a := a) (ℓ := ℓ₀)
        (x := ℓ₀ (c₀ (cycPos N a (outToN M t)))) (m := outToN M t) ?_ ?_ ?_
      · rw [← htm]
        omega
      · exact le_rfl
      · intro k hk
        have hk_lt : k < N := by omega
        have hmod_k : (o + (M + k - o)) % (N + M) = M + k := by
          rw [show o + (M + k - o) = M + k by omega,
            Nat.mod_eq_of_lt (by omega : M + k < N + M)]
        have htk_lt : M + k - o < m := by omega
        have hle := hmin (M + k - o) htk_lt
        rw [hmod_k] at hle
        have hlabel := label_cycPos_M_add h ha hb hℓ hk_lt
        rw [show M + k = k + M by omega, hlabel] at hle
        omega
    have hφo : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
        cycK c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o))) := by
      rw [hp_o, hmin_o]
    have hx0 : ℓ (c (cycPos (N + M) a o)) ≤ ℓ₀ (c₀ (cycPos N a 0)) := by
      have h1 : ℓ₀ (c₀ (cycPos N a 0)) = ℓ (c a) := by
        rw [← label_cycPos_zero h h₀ ha hℓ, hla0]
      rw [h1]
      exact hle0
    have hcycK := cycK_adj_or_both_none (c := c₀) (N := N) (a := a) (ℓ := ℓ₀)
      (G := G₀) h₀ hN ha hG₀ (x := ℓ (c (cycPos (N + M) a o))) hx0
    rcases hcycK with hadj | hboth
    · rw [hφo, hφt]
      exact Or.inr hadj
    · rw [hφo, hφt, hboth.1, hboth.2]
      exact Or.inl rfl

private lemma adj_blockProj_some_in_in {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    {G₀ : SimpleGraph (Option V₀)}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {o m : ℕ} (ho : o < N + M) (_hm1 : 1 ≤ m) (_hmL : m < N + M)
    (hin_o : 0 < o ∧ o < M)
    (hin_t : 0 < (o + m) % (N + M) ∧ (o + m) % (N + M) < M)
    (hlab : ℓ (c (cycPos (N + M) a ((o + m) % (N + M)))) =
      ℓ (c (cycPos (N + M) a o)) - 1) :
    blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
      blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a ((o + m) % (N + M))))) ∨
    G₀.Adj (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))))
      (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a ((o + m) % (N + M)))))) := by
  let t := (o + m) % (N + M)
  have ht_lt : t < N + M := Nat.mod_lt _ (by omega)
  have hp_o := blockProj_block h h₀ ha hb hcc hℓ hN (by omega : o ≤ M)
  have hp_t := blockProj_block h h₀ ha hb hcc hℓ hN (by omega : t ≤ M)
  have hla0 : ℓ (c (cycPos (N + M) a 0)) = ℓ (c a) := by
    rw [show cycPos (N + M) a 0 = a % (N + M) by simp [cycPos], c_mod_self_a h ha]
  have hlabt : ℓ (c (cycPos (N + M) a t)) = ℓ (c (cycPos (N + M) a o)) - 1 := hlab
  by_cases hxca : ℓ (c (cycPos (N + M) a o)) ≤ ℓ (c a)
  · have hmin_o : min (ℓ (c (cycPos (N + M) a o))) (ℓ (c a)) =
        ℓ (c (cycPos (N + M) a o)) := min_eq_left hxca
    have hmin_t : min (ℓ (c (cycPos (N + M) a t))) (ℓ (c a)) =
        ℓ (c (cycPos (N + M) a o)) - 1 := by
      rw [hlabt]
      exact min_eq_left (by omega)
    have hφo : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
        cycK c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o))) := by rw [hp_o, hmin_o]
    have hφt : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a t))) =
        cycK c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o)) - 1) := by rw [hp_t, hmin_t]
    have hx0 : ℓ (c (cycPos (N + M) a o)) ≤ ℓ₀ (c₀ (cycPos N a 0)) := by
      have h1 : ℓ₀ (c₀ (cycPos N a 0)) = ℓ (c a) := by
        rw [← label_cycPos_zero h h₀ ha hℓ, hla0]
      rw [h1]
      exact hxca
    rcases cycK_adj_or_both_none (c := c₀) (N := N) (a := a) (ℓ := ℓ₀)
      (G := G₀) h₀ hN ha hG₀ (x := ℓ (c (cycPos (N + M) a o))) hx0 with hadj | hboth
    · rw [hφo, hφt]
      exact Or.inr hadj
    · rw [hφo, hφt, hboth.1, hboth.2]
      exact Or.inl rfl
  · have hmin_o : min (ℓ (c (cycPos (N + M) a o))) (ℓ (c a)) = ℓ (c a) :=
      min_eq_right (by omega)
    have hmin_t : min (ℓ (c (cycPos (N + M) a t))) (ℓ (c a)) = ℓ (c a) := by
      rw [hlabt]
      exact min_eq_right (by omega)
    have hφo : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
        cycK c₀ N a ℓ₀ (ℓ (c a)) := by rw [hp_o, hmin_o]
    have hφt : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a t))) =
        cycK c₀ N a ℓ₀ (ℓ (c a)) := by rw [hp_t, hmin_t]
    rw [hφo, hφt]
    exact Or.inl rfl

private lemma adj_blockProj_none {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    {G₀ : SimpleGraph (Option V₀)}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {o : ℕ} (ho : o < N + M)
    (hT : IsCyclicTarget c (N + M) ℓ (cycPos (N + M) a o) none) :
    blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) = none ∨
    G₀.Adj (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o)))) none := by
  have all_ge : ∀ v₀ : V₀, ℓ (c (cycPos (N + M) a o)) ≤ ℓ₀ v₀ := by
    intro v₀
    obtain ⟨p, hp, rfl⟩ := h₀.exists_eq_lt hN v₀
    rw [hℓ p hp.le]
    exact hT (c (skipBlock a M p))
  by_cases hout_o : o = 0 ∨ M ≤ o
  · have hp_o := blockProj_outside h h₀ ha hb hcc hℓ hN ho hout_o
    have hT' : IsCyclicTarget c₀ N ℓ₀ (cycPos N a (outToN M o)) none := by
      intro v₀
      have h := all_ge v₀
      rw [hp_o.2] at h
      exact h
    have hadj : G₀.Adj (some (c₀ (cycPos N a (outToN M o)))) none :=
      (hG₀ _ _).2 ⟨cycPos N a (outToN M o),
        cycPos_lt (K := N) (a := a) (m := outToN M o) hN, Or.inl ⟨rfl, hT'⟩⟩
    rw [hp_o.1]
    exact Or.inr hadj
  · have hin_o : 0 < o ∧ o < M := by omega
    have hp_o := blockProj_block h h₀ ha hb hcc hℓ hN (by omega : o ≤ M)
    have hmin : min (ℓ (c (cycPos (N + M) a o))) (ℓ (c a)) =
        ℓ (c (cycPos (N + M) a o)) := min_eq_left (hT (c a))
    have hφo : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
        cycK c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o))) := by rw [hp_o, hmin]
    by_cases hk : cycK c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o))) = none
    · rw [hφo, hk]
      exact Or.inl rfl
    · cases hk' : cycK c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o))) with
      | none => exact absurd hk' hk
      | some v =>
        obtain ⟨m, hmN, hvm, hle, hmin1⟩ :=
          cycK_some_spec c₀ N a ℓ₀ (ℓ (c (cycPos (N + M) a o))) hk'
        have hle' : ℓ₀ (c₀ (cycPos N a m)) ≤ ℓ (c (cycPos (N + M) a o)) := by
          rwa [hvm] at hle
        have hge' : ℓ (c (cycPos (N + M) a o)) ≤ ℓ₀ (c₀ (cycPos N a m)) :=
          all_ge _
        have hv_eq : ℓ₀ (c₀ (cycPos N a m)) = ℓ (c (cycPos (N + M) a o)) :=
          le_antisymm hle' hge'
        have hT' : IsCyclicTarget c₀ N ℓ₀ (cycPos N a m) none := by
          intro v₀
          rw [hv_eq]
          exact all_ge v₀
        have hadj : G₀.Adj (some v) none := by
          refine (hG₀ (some v) none).2 ⟨cycPos N a m,
            cycPos_lt (K := N) (a := a) (m := m) hN, Or.inl ⟨?_, hT'⟩⟩
          rw [hvm]
        rw [hφo, hk']
        exact Or.inr hadj

private lemma adj_blockProj_some {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    {G₀ : SimpleGraph (Option V₀)}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {o m : ℕ} (ho : o < N + M) (hm1 : 1 ≤ m) (hmL : m < N + M)
    (hmin : ∀ k < m, ℓ (c (cycPos (N + M) a o)) ≤
      ℓ (c (cycPos (N + M) a ((o + k) % (N + M)))))
    (hlab : ℓ (c (cycPos (N + M) a ((o + m) % (N + M)))) =
      ℓ (c (cycPos (N + M) a o)) - 1) :
    blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))) =
      blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a ((o + m) % (N + M))))) ∨
    G₀.Adj (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a o))))
      (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc (some (c (cycPos (N + M) a ((o + m) % (N + M)))))) := by
  let t := (o + m) % (N + M)
  have ht_lt : t < N + M := Nat.mod_lt _ (by omega)
  by_cases hout_o : o = 0 ∨ M ≤ o
  · by_cases hout_t : t = 0 ∨ M ≤ t
    · exact adj_blockProj_some_out_out h h₀ hG₀ ha hb hcc hℓ hN ho hm1 hmL hout_o hout_t hmin hlab
    · have htin : 0 < t ∧ t < M := by omega
      exact adj_blockProj_some_out_in h h₀ hG₀ ha hb hcc hℓ hN ho hm1 hmL hout_o htin hmin hlab
  · have hin_o : 0 < o ∧ o < M := by omega
    by_cases hout_t : t = 0 ∨ M ≤ t
    · exact adj_blockProj_some_in_out h h₀ hG₀ ha hb hcc hℓ hN ho hm1 hmL hin_o hout_t hmin hlab
    · have hin_t : 0 < t ∧ t < M := by omega
      exact adj_blockProj_some_in_in h h₀ hG₀ ha hb hcc hℓ hN ho hm1 hmL hin_o hin_t hlab

private lemma adj_blockProj {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    {G : SimpleGraph (Option V)} {G₀ : SimpleGraph (Option V₀)}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG : IsCyclicCornerGraph c (N + M) ℓ G) (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {x y : Option V} (hxy : G.Adj x y) :
    blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc x = blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc y ∨
    G₀.Adj (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc x)
      (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc y) := by
  rcases (hG x y).1 hxy with ⟨i, hiL, ⟨rfl, hT⟩ | ⟨rfl, hT⟩⟩
  · let o := cycOff (N + M) a i
    have ho_lt : o < N + M := cycOff_lt (by omega)
    have hi_eq : i = cycPos (N + M) a o := (cycPos_cycOff (by omega) hiL).symm
    rw [hi_eq] at hT
    cases y with
    | none =>
      rcases adj_blockProj_none h h₀ hG₀ ha hb hcc hℓ hN ho_lt hT with h0 | hadj
      · rw [hi_eq]
        exact Or.inl h0
      · rw [hi_eq]
        exact Or.inr hadj
    | some v =>
      obtain ⟨m, hmIcc, hcm, hlabv, hmin⟩ := hT
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
      have hmL : m < N + M := by
        have hm_le_L : m ≤ N + M := (Finset.mem_Icc.mp hmIcc).2
        rcases lt_or_eq_of_le hm_le_L with hlt | hEq
        · exact hlt
        · exfalso
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (cycPos_lt (by omega))] at hcm
          rw [hcm] at hlabv
          omega
      have hpos_shift : ∀ k, k < N + M →
          (cycPos (N + M) a o + k) % (N + M) =
            cycPos (N + M) a ((o + k) % (N + M)) := by
        intro k hk
        exact (cycPos_cycOff_add' (K := N + M) (a := a) (m := o) (k := k)
          (by omega) ho_lt).symm
      have hmin' : ∀ k < m, ℓ (c (cycPos (N + M) a o)) ≤
          ℓ (c (cycPos (N + M) a ((o + k) % (N + M)))) := by
        intro k hk
        have hkL : k < N + M := by omega
        have h1 := hmin k hk
        rwa [hpos_shift k hkL] at h1
      have hcm' : c (cycPos (N + M) a ((o + m) % (N + M))) = v := by
        rw [← hpos_shift m hmL]
        exact hcm
      have hlab' : ℓ (c (cycPos (N + M) a ((o + m) % (N + M)))) =
          ℓ (c (cycPos (N + M) a o)) - 1 := by
        rw [hcm', hlabv]
      have hres := adj_blockProj_some h h₀ hG₀ ha hb hcc hℓ hN ho_lt hm1 hmL hmin' hlab'
      rw [hi_eq, ← hcm']
      exact hres
  · let o := cycOff (N + M) a i
    have ho_lt : o < N + M := cycOff_lt (by omega)
    have hi_eq : i = cycPos (N + M) a o := (cycPos_cycOff (by omega) hiL).symm
    rw [hi_eq] at hT
    cases x with
    | none =>
      rcases adj_blockProj_none h h₀ hG₀ ha hb hcc hℓ hN ho_lt hT with h0 | hadj
      · rw [hi_eq]
        exact Or.inl h0.symm
      · rw [hi_eq]
        exact Or.inr hadj.symm
    | some v =>
      obtain ⟨m, hmIcc, hcm, hlabv, hmin⟩ := hT
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
      have hmL : m < N + M := by
        have hm_le_L : m ≤ N + M := (Finset.mem_Icc.mp hmIcc).2
        rcases lt_or_eq_of_le hm_le_L with hlt | hEq
        · exact hlt
        · exfalso
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (cycPos_lt (by omega))] at hcm
          rw [hcm] at hlabv
          omega
      have hpos_shift : ∀ k, k < N + M →
          (cycPos (N + M) a o + k) % (N + M) =
            cycPos (N + M) a ((o + k) % (N + M)) := by
        intro k hk
        exact (cycPos_cycOff_add' (K := N + M) (a := a) (m := o) (k := k)
          (by omega) ho_lt).symm
      have hmin' : ∀ k < m, ℓ (c (cycPos (N + M) a o)) ≤
          ℓ (c (cycPos (N + M) a ((o + k) % (N + M)))) := by
        intro k hk
        have hkL : k < N + M := by omega
        have h1 := hmin k hk
        rwa [hpos_shift k hkL] at h1
      have hcm' : c (cycPos (N + M) a ((o + m) % (N + M))) = v := by
        rw [← hpos_shift m hmL]
        exact hcm
      have hlab' : ℓ (c (cycPos (N + M) a ((o + m) % (N + M)))) =
          ℓ (c (cycPos (N + M) a o)) - 1 := by
        rw [hcm', hlabv]
      have hres := adj_blockProj_some h h₀ hG₀ ha hb hcc hℓ hN ho_lt hm1 hmL hmin' hlab'
      rw [hi_eq, ← hcm']
      rcases hres with heq | hadj
      · exact Or.inl heq.symm
      · exact Or.inr hadj.symm

private lemma exists_walk_blockProj {a M N : ℕ} {ℓ : V → ℤ} {ℓ₀ : V₀ → ℤ}
    {G : SimpleGraph (Option V)} {G₀ : SimpleGraph (Option V₀)}
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG : IsCyclicCornerGraph c (N + M) ℓ G) (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    (hN : 0 < N) {x y : Option V} (P : G.Walk x y) :
    ∃ Q : G₀.Walk (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc x)
      (blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc y), Q.length ≤ P.length := by
  induction P with
  | nil => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | cons hadj w ih =>
    rename_i x v y
    obtain ⟨w', hw'⟩ := ih
    rcases adj_blockProj h h₀ hG hG₀ ha hb hcc hℓ hN hadj with heq | hadjL
    · refine ⟨w'.copy heq.symm rfl, ?_⟩
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
      exact le_trans hw' (Nat.le_succ _)
    · refine ⟨SimpleGraph.Walk.cons hadjL w', ?_⟩
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
      exact Nat.succ_le_succ hw'

/-- **Removing a block does not increase the distances.** Let the labelled contour `c₀` be the
labelled contour `c` without the part between two visits `a` and `a + M` of the same vertex. Then
the distances in the graph drawn from the corners of `c₀` are at most those in the graph drawn from
the corners of `c`. -/
theorem IsCyclicCornerGraph.dist_le_dist_skipBlock
    (h : IsLabelledContour c (N + M) ℓ) (h₀ : IsLabelledContour c₀ N ℓ₀)
    (hG : IsCyclicCornerGraph c (N + M) ℓ G)
    (hG₀ : IsCyclicCornerGraph c₀ N ℓ₀ G₀)
    (ha : a ≤ N) (hb : c a = c (a + M))
    (hcc : ∀ i ≤ N, ∀ j ≤ N, c₀ i = c₀ j ↔ c (skipBlock a M i) = c (skipBlock a M j))
    (hℓ : ∀ i ≤ N, ℓ₀ (c₀ i) = ℓ (c (skipBlock a M i)))
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    G₀.dist (some (c₀ i)) (some (c₀ j)) ≤
      G.dist (some (c (skipBlock a M i))) (some (c (skipBlock a M j))) := by
  by_cases hN : N = 0
  · subst hN
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0
    subst hj0
    simp [skipBlock_eq_zero, SimpleGraph.dist_self]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let x : Option V := some (c (skipBlock a M i))
    let y : Option V := some (c (skipBlock a M j))
    have hxφ : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc x = some (c₀ i) :=
      blockProj_of_mem h₀ hcc hi
    have hyφ : blockProj c c₀ N M a ℓ ℓ₀ h₀ hcc y = some (c₀ j) :=
      blockProj_of_mem h₀ hcc hj
    have hconn : G.Connected :=
      IsCyclicCornerGraph.connected (c := c) (K := N + M) (ℓ := ℓ) (G := G) h (by omega) hG
    obtain ⟨P, hP⟩ := (hconn x y).exists_walk_length_eq_dist
    obtain ⟨Q, hQ⟩ := exists_walk_blockProj h h₀ hG hG₀ ha hb hcc hℓ hNpos P
    have hdist : G₀.dist (some (c₀ i)) (some (c₀ j)) ≤ Q.length := by
      rw [← hxφ, ← hyφ]
      exact SimpleGraph.dist_le Q
    have hQle : Q.length ≤ G.dist x y := by
      rw [← hP]
      exact hQ
    exact le_trans hdist hQle

end BrownianMap

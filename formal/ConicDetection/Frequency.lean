import ConicDetection.Rigidity

/-!
# A repeated matching forces a zero defect

The argument applies to arbitrary linear codes of bounded agreement.
If one permutation is used at r sites, the corresponding row differences
lie on a common line. Pairwise intersection of supports then makes the
difference of any quadratic row statistics vanish in odd characteristic.
-/

namespace ConicDetection

open Finset PhaseDetection.Refinement QuadraticMap

variable {I J K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
variable [Fintype J] {L : J → V →ₗ[K] K} {r : ℕ}

/-- A common kernel of r readouts has dimension at most one. -/
theorem Agreement.common_line (hL : Agreement L r) (hn : r < Fintype.card J)
    (s : Finset J) (hs : r ≤ #s) {d : V} (hd : d ≠ 0)
    (hz : ∀ j ∈ s, L j d = 0) (x : V) (hx : ∀ j ∈ s, L j x = 0) :
    ∃ a : K, x = a • d := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, L t d ≠ 0 := by
    by_contra! hu
    exact hd (hL.separates hn d 0 (by simp [hu]))
  let a := L t x / L t d
  refine ⟨a, ?_⟩
  by_contra hne
  have hi : insert t s ⊆ hits L x (a • d) := by
    intro j hj
    rw [mem_hits, map_smul, smul_eq_mul]
    rcases mem_insert.mp hj with rfl | hjs
    · exact (div_mul_cancel₀ _ ht).symm
    · rw [hx j hjs, hz j hjs, mul_zero]
  have he := (card_le_card hi).trans (hL x _ hne)
  rw [card_insert_of_notMem (fun ht' => ht (hz t ht'))] at he
  omega

variable [Fintype I] {π τ : J → Equiv.Perm I} {Q : QuadraticForm K V}
variable {X Y : I → V}

/-- This is the polarized common-factor argument for a quadratic statistic. -/
theorem line_defect_zero (hL : Agreement L r) (hn : 2 * r < Fintype.card J)
    (h2 : (2 : K) ≠ 0) (hm : Match L π τ X Y) (Q : QuadraticForm K V)
    (σ : Equiv.Perm I) (d : V) (hd : d ≠ 0) (c : I → K)
    (he : ∀ i, X (σ i) - Y i = c i • d) : defect Q X Y = 0 := by
  let w := ∑ i, c i • (X (σ i) + Y i)
  have hw : w = 0 := by
    apply (hL.intersect hn d w _).resolve_left hd
    intro t
    have hs : (∑ i, L t (X (σ i)) ^ 2) = ∑ i, L t (Y i) ^ 2 := by
      rw [Equiv.sum_comp σ (fun i => L t (X i) ^ 2)]
      simp_rw [(hm t _).1]
      exact (Equiv.sum_comp (π t) (fun i => L t (X i) ^ 2)).symm
    simp only [w, map_sum, mul_sum]
    suffices h : ∀ i, L t d * L t (c i • (X (σ i) + Y i)) =
        L t (X (σ i)) ^ 2 - L t (Y i) ^ 2 by
      simp_rw [h]
      rw [sum_sub_distrib, hs, sub_self]
    intro i
    rw [map_smul, map_add, smul_eq_mul, sq_sub_sq, ← map_sub, he, map_smul, smul_eq_mul]
    ring
  have hi (i : I) : Q.polarBilin d (c i • (X (σ i) + Y i)) =
      2 * Q (X (σ i)) - 2 * Q (Y i) := by
    rw [map_smul, ← LinearMap.map_smul₂, ← he]
    change polar Q _ _ = _
    rw [Q.polar_sub_left, Q.polar_add_right, Q.polar_add_right, Q.polar_self,
      Q.polar_self, polar_comm Q (Y i), two_smul, two_smul]
    ring
  have hsum : Q.polarBilin d w = 0 := by rw [hw, map_zero]
  simp only [w, map_sum, hi, sum_sub_distrib, ← mul_sum, ← mul_sub] at hsum
  rw [Equiv.sum_comp σ (fun i => Q (X i))] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left h2

/-- A permutation in a nontrivial witness occurs strictly fewer than r times. -/
theorem permutation_frequency (hL : Agreement L r) (hn : 2 * r < Fintype.card J)
    (h2 : (2 : K) ≠ 0) (hm : Match L π τ X Y) (hd : defect Q X Y ≠ 0)
    (σ : Equiv.Perm I) (s : Finset J) (hs : ∀ t ∈ s, π t = σ) : #s < r := by
  by_contra! hcard
  obtain ⟨a, ha⟩ : ∃ a, X (σ a) ≠ Y a := by
    by_contra! hu
    apply hd
    rw [defect, ← Equiv.sum_comp σ (fun i => Q (X i))]
    simp [hu]
  have hz (i : I) (t : J) (ht : t ∈ s) : L t (X (σ i) - Y i) = 0 := by
    rw [map_sub, ← hs t ht, (hm t i).1, sub_self]
  choose c hc using fun i =>
    hL.common_line (by omega) s hcard (sub_ne_zero.mpr ha) (hz a) _ (hz i)
  exact hd (line_defect_zero hL hn h2 hm Q σ _ (sub_ne_zero.mpr ha) c hc)

/-- For conic readouts, each permutation is used at most once. -/
theorem distinct_permutations (hL : Agreement L 2) (hn : 4 < Fintype.card J)
    (h2 : (2 : K) ≠ 0) (hm : Match L π τ X Y) (hd : defect Q X Y ≠ 0) :
    Function.Injective π := by
  classical
  intro a b he
  let s : Finset J := {a, b}
  have hπ : ∀ t ∈ s, π t = π b := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact he
    · rw [mem_singleton.mp ht]
  have h := permutation_frequency hL hn h2 hm hd _ s hπ
  exact card_le_one.mp (show #s ≤ 1 by omega) a (by simp [s]) b (by simp [s])

end ConicDetection

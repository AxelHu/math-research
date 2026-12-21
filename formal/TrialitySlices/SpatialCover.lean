import TrialitySlices.Separation
import TrialitySlices.LayerEnergy

/-!
# Common real changes of scale and two-sided counting

The number of coarse spatial cells is an input. Within one such cell the
two matrices represented on a pair of indices use the same real change
of scale. Their relative element carries the arithmetic data. We deduce
the signed level counts, including antipodal pairs, and hence the squared
norm bound for a sum of layers.
-/

namespace TrialitySlices

open Finset
open scoped RealInnerProductSpace

variable {ι V R F : Type*} [NormedAddCommGroup V]
  [NormedRing R] [NormedAlgebra ℝ R] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def signDist (x y : V) : ℝ := min ‖x - y‖ ‖x + y‖

/-- At most one index per coarse spatial cell can lie close to one
oriented level. -/
theorem oriented_card {n : ℕ} (s : Finset ι) (v : ι → V)
    (f : ι → Fin n) {r : ℝ}
    (apart : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i ≠ j → 2 * r < ‖v i - v j‖)
    (w : V) :
    (s.filter fun i ↦ ‖v i - w‖ ≤ r).card ≤ n := by
  rw [← Fintype.card_fin n, ← card_univ]
  apply card_le_card_of_injOn f (fun i _ ↦ mem_univ (f i))
  intro i hi j hj he
  obtain ⟨hi', hir⟩ := mem_filter.mp hi
  obtain ⟨hj', hjr⟩ := mem_filter.mp hj
  by_contra hij
  apply (apart i hi' j hj' he hij).not_ge
  rw [two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub (v i) w (v j)).trans
  rw [norm_sub_rev w]
  exact add_le_add hir hjr

theorem unoriented_card {n : ℕ} (s : Finset ι) (v : ι → V)
    (f : ι → Fin n) {r : ℝ}
    (apart : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i ≠ j → 2 * r < ‖v i - v j‖)
    (w : V) :
    (s.filter fun i ↦ signDist w (v i) ≤ r).card ≤ n + n := by
  classical
  let left := s.filter fun i ↦ ‖v i - w‖ ≤ r
  let right := s.filter fun i ↦ ‖v i - -w‖ ≤ r
  have hsub : (s.filter fun i ↦ signDist w (v i) ≤ r) ⊆ left ∪ right := by
    intro i hi
    obtain ⟨hi', hir⟩ := mem_filter.mp hi
    apply mem_union.mpr
    rcases min_le_iff.mp hir with h | h
    · exact Or.inl (mem_filter.mpr ⟨hi', by rwa [norm_sub_rev]⟩)
    · exact Or.inr (mem_filter.mpr ⟨hi', by rwa [sub_neg_eq_add, add_comm]⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (oriented_card s v f apart w) (oriented_card s v f apart (-w))))

variable [InnerProductSpace ℝ V]

/-- The maps `A`, `B` can be different for distinct pairs of indices.
There is no hypothesis here on the distance between `v i` and `v j`.
For radii bounded below one may take singleton cells. -/
def SpatialCover (T : CliffordTrace V R) (P : Roots) (s : Finset ι) (v : ι → V)
    (C t q K β c r : ℝ) : Prop :=
  ∃ (n : ℕ) (f : ι → Fin n), (n : ℝ) * q ≤ K * r ^ β ∧
    ∀ i ∈ s, ∀ j ∈ s, f i = f j → i ≠ j →
    ∃ (A B : V → V) (x : V) (H : ℝ),
      Nonempty (ArithmeticPair T P C H A B) ∧ 1 ≤ H ∧ 1 ≤ ‖x‖ ∧
      A x = v i ∧ B x = v j ∧ H ^ (2 * t + 1) * (2 * r) < c

/-- From a bound on spatial covering numbers and the real pair data to
an estimate in any real Hilbert space. The parameter `c` is fixed before
the layer family and the observation are chosen. -/
theorem arithmetic_layer_energy (T : CliffordTrace V R) (P : Roots)
    {C t : ℝ} (hC : 0 < C) (ht : 0 ≤ t) (hf : RothFinite P.θ t) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (s : Finset ι) (v : ι → V) (u : ι → F) (q S β L A K : ℝ),
      0 ≤ q → 0 < S → β < 2 → 0 ≤ L → 0 ≤ K →
      (s.card : ℝ) * q ≤ A →
      (∀ i ∈ s, ∀ j ∈ s, ⟪u i, u j⟫ ≤ L * S / (1 + S * signDist (v i) (v j)) ^ 2) →
      (∀ r, S⁻¹ ≤ r → SpatialCover T P s v C t q K β c r) →
      ‖∑ i ∈ s, q • u i‖ ^ 2 ≤ A * (L * (2 * K) * S ^ (1 - β) * shellFactor β) := by
  obtain ⟨c, hc, hsep⟩ := separation T P hC ht hf
  refine ⟨c, hc, ?_⟩
  intro s v u q S β L A K hq hS hβ hL hK hmass hpair hcov
  refine layer_energy (a := fun _ ↦ q) (δ := fun i j ↦ signDist (v i) (v j))
    hS hβ hL (by positivity) (fun _ ↦ hq)
    (fun i j ↦ le_min (norm_nonneg _) (norm_nonneg _)) ?_ hpair ?_
  · rwa [sum_const, nsmul_eq_mul]
  intro i _ r hr
  obtain ⟨n, f, hnum, hreal⟩ := hcov r hr
  have hfar : ∀ j ∈ s, ∀ k ∈ s, f j = f k → j ≠ k → 2 * r < ‖v j - v k‖ := by
    intro j hj k hk he hne
    obtain ⟨A', B', x, H, ⟨U⟩, hH, hx, hA, hB, hscale⟩ := hreal j hj k hk he hne
    have h := (hscale.trans_le (le_mul_of_one_le_right hc.le hx)).trans_le
      (hsep H A' B' hH U x)
    rw [hA, hB] at h
    have hh := zero_lt_one.trans_le hH
    exact lt_of_mul_lt_mul_left h (by positivity)
  rw [sum_const, nsmul_eq_mul]
  have hcard := unoriented_card s v f hfar (v i)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hq).trans
  rw [Nat.cast_add, add_mul, ← two_mul, mul_assoc 2 K]
  exact mul_le_mul_of_nonneg_left hnum (by norm_num)

end TrialitySlices

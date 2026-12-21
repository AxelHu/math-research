import TwoLines.NonSimilarity
import TwoLines.AffineSupport

/-!
# Explicit hypotheses of the planar questions

The index set is finite and the probabilities are real, strictly
between zero and one. The differential has a common strict upper
bound on the open square. Strong separation is recorded separately.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

variable {I : Type*} [Fintype I]

structure PlanarSystem (F : I → ℂ → ℂ) : Prop where
  letters : 2 ≤ Fintype.card I
  distinct : Function.Injective F
  coordinate : ∀ i, ConformalCoordinate (F i)
  contraction : ∃ c : ℝ, c < 1 ∧ ∀ i, ∀ z ∈ U, ‖fderiv ℝ (F i) z‖ ≤ c

structure SelfConformal (F : I → ℂ → ℂ) (μ : Measure ℂ) : Prop where
  system : PlanarSystem F
  probability : IsProbabilityMeasure μ
  supported : μ.support ⊆ U
  full : μ U = 1
  invariant : ∃ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧
    (∑ i, p i) = 1 ∧ μ = ∑ i, ENNReal.ofReal (p i) • μ.map (F i)

structure PlanarAttractor (F : I → ℂ → ℂ) (K : Set ℂ) : Prop where
  system : PlanarSystem F
  inhabited : K.Nonempty
  compact : IsCompact K
  inside : K ⊆ U
  invariant : K = ⋃ i, F i '' K

variable (N : ℕ) [NeZero N]

theorem family_injective : Function.Injective (f (N := N)) := by
  intro i j h
  by_contra hne
  have hz := U_subset_box zero_mem_U
  exact Set.disjoint_left.mp (strong_separation N hne)
    (mem_image_of_mem (f i) hz) ⟨0, hz, by rw [h]⟩

theorem planar_system : PlanarSystem (f (N := N)) where
  letters := by
    have hN := NeZero.pos N
    simp only [Letter, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  distinct := family_injective N
  coordinate := branch_coordinate
  contraction := ⟨1/20, by norm_num, fun i _ hz =>
    (f_real_contraction i (U_subset_box hz)).2.le⟩

theorem planar_attractor : PlanarAttractor (f (N := N)) (attractor N) where
  system := planar_system N
  inhabited := attractor_nonempty N
  compact := attractor_compact N
  inside := attractor_subset_U N
  invariant := attractor_invEq N

theorem law_full_square : law N U = 1 := by
  apply one_le_prob_iff.mp
  exact (law_attractor N).symm.le.trans (measure_mono (attractor_subset_U N))

theorem law_real_stationary :
    law N = ∑ i : Letter N, ENNReal.ofReal (radix N)⁻¹ • (law N).map (f i) := by
  rw [← weight_real N, ← Finset.smul_sum]
  exact law_stationary N

theorem law_selfConformal : SelfConformal (f (N := N)) (law N) where
  system := planar_system N
  probability := inferInstance
  supported := by rw [law_support]; exact attractor_subset_U N
  full := law_full_square N
  invariant := by
    refine ⟨fun _ => (radix N)⁻¹, fun _ =>
      ⟨inv_pos.mpr (radix_pos N), inv_lt_one_of_one_lt₀ (one_lt_radix N)⟩,
      ?_, law_real_stationary N⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Letter N) : ℝ) = radix N := by simp [Letter, radix]
    rw [hc, mul_inv_cancel₀ (radix_pos N).ne']

end
end TwoLines

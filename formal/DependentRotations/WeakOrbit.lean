import DependentRotations.WeakMean
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Stability of the class of centered test vectors

The distance on the averaging group is a parameter. A word normalizing the
group need only transport its law by a distance-nonincreasing map.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset MeasureTheory

variable {G E ι : Type*} [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure G} {d : G → G → ℝ} {L : ℝ}

abbrev orbitAction (R : G → E ≃ₗᵢ[ℝ] E) : G → E → E := fun g x => R g x

variable {R : G → E ≃ₗᵢ[ℝ] E}

theorem CenteredOrbit.weighted (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (y : ι → E)
    (hy : ∀ i ∈ s, CenteredOrbit μ (orbitAction R) d (y i) L) :
    CenteredOrbit μ (orbitAction R) d (∑ i ∈ s, w i • y i) L := by
  have he (g : G) : orbitAction R g (∑ i ∈ s, w i • y i) =
      ∑ i ∈ s, w i • orbitAction R g (y i) := by
    simp only [orbitAction, map_sum, map_smul]
  have hi : ∀ i ∈ s, Integrable (fun g => w i • orbitAction R g (y i)) μ :=
    fun i h => (hy i h).integrable.smul (w i)
  constructor
  · simp only [he]
    exact integrable_finset_sum s hi
  · simp only [he]
    rw [integral_finset_sum s hi]
    refine sum_eq_zero ?_
    intro i h
    rw [integral_smul, (hy i h).centered, smul_zero]
  · intro g g'
    rw [he, he, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, w i * (d g g' * L) := by
        refine sum_le_sum ?_
        intro i h
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i h)]
        exact mul_le_mul_of_nonneg_left ((hy i h).displacement g g') (hw i h)
      _ = _ := by rw [← sum_mul, hw1, one_mul]

theorem CenteredOrbit.uniform {N : ℕ} (hN : 0 < N) (y : ℕ → E)
    (hy : ∀ i < N, CenteredOrbit μ (orbitAction R) d (y i) L) :
    CenteredOrbit μ (orbitAction R) d (average N y) L := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [average, smul_sum]
  refine CenteredOrbit.weighted (range N) (w := fun _ => (N:ℝ)⁻¹)
    (fun _ _ => (inv_pos.mpr hn).le) ?_ y (fun i hi => hy i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']

/-- A normalizing isometry, for example the inverse of a word operator. -/
def Normalizes (μ : Measure G) (R : G → E ≃ₗᵢ[ℝ] E) (d : G → G → ℝ)
    (T : E ≃ₗᵢ[ℝ] E) : Prop :=
  ∃ σ : G → G, MeasurePreserving σ μ μ ∧
    (∀ g h, d (σ g) (σ h) ≤ d g h) ∧ ∀ g y, R g (T y) = T (R (σ g) y)

variable [CompleteSpace E]

theorem Normalizes.preserve {T : E ≃ₗᵢ[ℝ] E}
    (hT : Normalizes μ R d T) {y : E} (hy : CenteredOrbit μ (orbitAction R) d y L)
    (hL : 0 ≤ L) : CenteredOrbit μ (orbitAction R) d (T y) L := by
  obtain ⟨σ, hσ, hd, he⟩ := hT
  let U := T.toContinuousLinearEquiv.toContinuousLinearMap
  let f := fun g => orbitAction R g y
  have hi : Integrable (f ∘ σ) μ := hσ.integrable_comp_of_integrable hy.integrable
  have hz : ∫ g, f (σ g) ∂μ = 0 := by
    have hm : AEStronglyMeasurable f (Measure.map σ μ) := by
      rw [hσ.map_eq]
      exact hy.integrable.aestronglyMeasurable
    rw [← integral_map hσ.aemeasurable hm, hσ.map_eq]
    exact hy.centered
  have heq : (fun g => orbitAction R g (T y)) = fun g => U ((f ∘ σ) g) :=
    funext fun g => he g y
  constructor
  · rw [heq]
    exact U.integrable_comp hi
  · rw [heq, U.integral_comp_comm hi]
    change U (∫ g, f (σ g) ∂μ) = 0
    rw [hz, map_zero]
  · intro g g'
    change ‖R g (T y) - R g' (T y)‖ ≤ _
    rw [he, he, ← map_sub, LinearIsometryEquiv.norm_map]
    exact (hy.displacement _ _).trans (mul_le_mul_of_nonneg_right (hd g g') hL)

end DependentRotations.Mixing

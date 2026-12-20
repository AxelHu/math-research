import SpectralThresholds.Return
import SpectralThresholds.Gap

/-! Periodicity from conditional residuals. The dyadic approximants
can be unrelated and need not minimize the error. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function MeasurableSpace Finset
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

variable [IsFiniteMeasure μ] {e : α → ℂ} {b : ℕ}

def dyadicSmall (b : ℕ) (R : ℕ → ℝ) : Prop :=
  ∃ J : ℕ, ∀ j ≥ J, 32 * (2:ℝ)^j * ((b : ℝ)/2)^2 * R j ≤ 1

theorem periodic_of_conditional (he : Coordinate μ T b e) (hinj : Injective e)
    (F : ℕ → Packet μ T) (hs : ∀ j, (F j).freq.card ≤ 2^j) :
    ∀ᵐ x ∂μ, dyadicSmall b (fun j => residual e (F j) x) →
      ∃ h : ℕ, 0 < h ∧ T^[h] x = x := by
  have hp (h : ℕ) : ∀ᵐ x ∂μ, displacement μ T e h x = 0 → T^[h] x = x := by
    have hz := conditional_zero (T := T) (sq_integrable (shift_mem he.preserve he.mem h))
      (Eventually.of_forall fun _ => sq_nonneg _)
    filter_upwards [hz] with x hx
    intro hd
    apply hinj
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hx hd)))
  have hd (h : ℕ) : ∀ᵐ x ∂μ, 0 ≤ displacement μ T e h x :=
    energy_nonneg μ T _
  have hu (j h : ℕ) := return_bound he (F j) h
  have hl (j h : ℕ) := displacement_bound he (F j) h
  filter_upwards [ae_all_iff.mpr hp, ae_all_iff.mpr hd,
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (hu j)),
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (hl j))] with x hx hd' hu' hl'
  rintro ⟨J, hJ⟩
  let L := (b : ℝ)/2
  have hL : 0 < L := by
    have hb : (2 : ℝ) ≤ b := by exact_mod_cast he.radix
    unfold L
    linarith
  let t := (2:ℝ)^J * L^2
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨h, hh, hc⟩ := (F J).small_phase x (show 0 < 1/(8*t) by positivity)
  refine ⟨h, hh, hx h ?_⟩
  let D := displacement μ T e h x
  have hc' := (lt_div_iff₀ (show 0 < 8*t by positivity)).mp hc
  have h₀ : 32 * t * residual e (F J) x ≤ 1 := by
    unfold t L
    linarith only [hJ J le_rfl]
  have h₁ : D ≤ 8 * residual e (F J) x + 2 * phaseCost (F J) x h := hu' J h
  have h₂ : 2 * (2:ℝ)^J * L^2 * D ≤ 1 := by
    rw [mul_assoc 2 ((2:ℝ)^J)]
    change 2 * t * D ≤ 1
    linarith only [h₀, hc', mul_le_mul_of_nonneg_left h₁ ht.le]
  refine dyadic_gap hL (hd' h) h₂ hJ ?_
  intro j _
  have hm : ((F j).freq.card : ℝ) ≤ 2^j := by exact_mod_cast hs j
  exact (hl' j h).trans <| add_le_add
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) le_rfl

end SpectralThresholds

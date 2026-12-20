import SpectralThresholds.Period
import Mathlib.Analysis.PSeries

/-! From the dyadic L² errors to pointwise control of the
conditional residuals. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function MeasurableSpace Finset
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

open scoped ENNReal Topology

lemma pointwise_summable {f : ℕ → α → ℝ} (hm : ∀ j, Measurable (f j))
    (hi : ∀ j, Integrable (f j) μ) (hp : ∀ j, 0 ≤ᵐ[μ] f j)
    (hs : Summable (fun j => ∫ x, f j x ∂μ)) :
    ∀ᵐ x ∂μ, Summable (fun j => f j x) := by
  let g := fun j x => ENNReal.ofReal (f j x)
  have hg (j) : Measurable (g j) := (hm j).ennreal_ofReal
  have ht : ∫⁻ x, ∑' j, g j x ∂μ ≠ ∞ := by
    have he (j) : ∫⁻ x, g j x ∂μ = ENNReal.ofReal (∫ x, f j x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi j) (hp j)).symm
    rw [lintegral_tsum fun j => (hg j).aemeasurable]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg_of_ae (hp j)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hg) ht, ae_all_iff.mpr hp] with x hx hx'
  have h := ENNReal.summable_toReal hx.ne
  have he (j) : (g j x).toReal = f j x := ENNReal.toReal_ofReal (hx' j)
  exact (funext he) ▸ h

def squaredError (e : α → ℂ) (F : Packet μ T) :=
  ∫ x, ‖(e-F.value) x‖^2 ∂μ

lemma squaredError_nonneg (e : α → ℂ) (F : Packet μ T) :
    0 ≤ squaredError e F := integral_nonneg (fun _ => sq_nonneg _)

lemma small_of_tendsto (b : ℕ) {r : ℕ → ℝ}
    (h : Tendsto (fun j => (2:ℝ)^j * r j) atTop (𝓝 0)) :
    dyadicSmall b r := by
  have ht := h.const_mul (32 * ((b : ℝ)/2)^2)
  rw [mul_zero] at ht
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (ht.eventually_lt_const zero_lt_one)
  exact ⟨J,fun j hj => by linarith only [hJ j hj]⟩

variable [IsFiniteMeasure μ] {b : ℕ} {e : α → ℂ}

omit [IsFiniteMeasure μ] in
lemma residual_measurable (e : α → ℂ) (F : Packet μ T) :
    Measurable[invariants T] (residual e F) :=
  stronglyMeasurable_condExp.measurable

theorem periodic_of_dyadic_sum (he : Coordinate μ T b e) (hinj : Injective e)
    (F : ℕ → Packet μ T) (hc : ∀ j, (F j).freq.card ≤ 2^j)
    (hs : Summable (fun j => (2:ℝ)^j * squaredError e (F j))) :
    ∀ᵐ x ∂μ, ∃ h : ℕ, 0 < h ∧ T^[h] x = x := by
  let f (j : ℕ) (x : α) := (2:ℝ)^j * residual e (F j) x
  have hm (j) : Measurable (f j) :=
    measurable_const.mul <| (residual_measurable e (F j)).mono (invariants_le T) le_rfl
  have hi (j) : Integrable (f j) μ := integrable_condExp.const_mul _
  have hp (j) : 0 ≤ᵐ[μ] f j := by
    filter_upwards [energy_nonneg μ T (e-(F j).value)] with x hx
    exact mul_nonneg (by positivity) hx
  have heq (j) : ∫ x, f j x ∂μ = (2:ℝ)^j * squaredError e (F j) := by
    unfold f residual energy squaredError
    rw [integral_const_mul, integral_condExp (invariants_le T)]
  have ht : Summable (fun j => ∫ x, f j x ∂μ) := by
    simp_rw [heq]
    exact hs
  filter_upwards [periodic_of_conditional he hinj F hc,
    pointwise_summable hm hi hp ht] with x hx hv
  exact hx (small_of_tendsto _ hv.tendsto_atTop_zero)

theorem periodic_of_envelope (he : Coordinate μ T b e) (hinj : Injective e)
    {s : ℕ → ℝ} (hn : ∀ m, 0 ≤ s m) (hm : ∀ ⦃m n⦄, 0 < m → m ≤ n → s n ≤ s m)
    (hs : Summable s) (ha : ∀ m : ℕ, 0 < m → ∃ F : Packet μ T,
      F.freq.card ≤ m ∧ squaredError e F ≤ s m) :
    ∀ᵐ x ∂μ, ∃ h : ℕ, 0 < h ∧ T^[h] x = x := by
  choose F hc he' using fun j : ℕ => ha (2^j) (by positivity)
  apply periodic_of_dyadic_sum he hinj F hc
  exact ((summable_condensed_iff_of_nonneg hn hm).mpr hs).of_nonneg_of_le
    (fun _ => mul_nonneg (by positivity) (squaredError_nonneg _ _))
    (fun j => mul_le_mul_of_nonneg_left (he' j) (by positivity))

end SpectralThresholds

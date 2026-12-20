import SpectralThresholds.Orthogonal
import SpectralThresholds.Energy

/-! Conditional comparison of any vector with a packet. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function MeasurableSpace Finset
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

namespace Packet

variable (F : Packet μ T)

def weight (x : α) := ∑ c ∈ F.freq, ‖F.part c x‖

lemma weight_nonneg (x : α) : 0 ≤ F.weight x :=
  sum_nonneg fun _ _ => norm_nonneg _

lemma weight_mem : MemLp F.weight 2 μ :=
  memLp_finset_sum F.freq fun c hc => (F.square c hc).norm

lemma weight_measurable (hT : MeasurePreserving T μ μ) :
    AEStronglyMeasurable[invariants T] F.weight μ := by
  apply invariant_measurable hT F.weight_mem.aestronglyMeasurable
  have h : ∀ᵐ x ∂μ, ∀ c ∈ F.freq, F.part c (T x) = c * F.part c x :=
    (ae_ball_iff F.freq.countable_toSet).mpr fun c hc => F.eigen c hc
  filter_upwards [h] with x hx
  exact sum_congr rfl fun c hc => by rw [hx c hc, norm_mul, F.unit c hc, one_mul]

lemma cross_bound (v : α → ℂ) (x : α) :
    ‖v x‖^2 + ‖F.value x‖^2 ≤ ‖(v-F.value) x‖^2 + 2 * (F.weight x * ‖v x‖) := by
  have hw : ‖F.value x‖ ≤ F.weight x := by
    rw [value, sum_apply]
    exact norm_sum_le _ _
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (v x) (F.value x)) 2
  rw [sq_abs] at hs
  rw [Pi.sub_apply]
  nlinarith only [hs, mul_le_mul_of_nonneg_right hw (norm_nonneg (v x))]

lemma complete_squares (x : α) (d : ℝ) :
    2 * (F.weight x * d) ≤ (∑ c ∈ F.freq, ‖F.part c x‖^2) + F.freq.card * d^2 := by
  let f := fun c => ‖F.part c x‖
  have hc (c : ℂ) (_ : c ∈ F.freq) : 2 * (f c * d) ≤ f c ^ 2 + d ^ 2 := by
    nlinarith only [sq_nonneg (f c - d)]
  have he := sum_le_sum hc
  rw [← mul_sum, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at he
  exact he

variable [IsFiniteMeasure μ]

lemma compare (hT : MeasurePreserving T μ μ) {v : α → ℂ} (hv : MemLp v 2 μ) :
    ∀ᵐ x ∂μ, energy μ T v x + (∑ c ∈ F.freq, ‖F.part c x‖^2) ≤
      energy μ T (v-F.value) x + 2 * (F.weight x *
        μ[fun y => ‖v y‖ | invariants T] x) := by
  let a := fun x => ‖v x‖^2
  let g := fun x => ‖F.value x‖^2
  let r := fun x => ‖(v-F.value) x‖^2
  let s := fun x => ‖v x‖
  have ha : Integrable a μ := sq_integrable hv
  have hg : Integrable g μ := sq_integrable F.mem
  have hr : Integrable r μ := sq_integrable (hv.sub F.mem)
  have hs : Integrable s μ := hv.norm.integrable (by norm_num)
  have hp : Integrable (F.weight * s) μ := F.weight_mem.integrable_mul hv.norm
  have ht : a+g ≤ᵐ[μ] r + (2 : ℝ) • (F.weight*s) :=
    Eventually.of_forall (F.cross_bound v)
  have h := condExp_mono (m := invariants T) (ha.add hg) (hr.add (hp.smul (2 : ℝ))) ht
  filter_upwards [h, condExp_add ha hg (invariants T),
    condExp_add hr (hp.smul (2 : ℝ)) (invariants T),
    condExp_smul (μ := μ) (2 : ℝ) (F.weight*s) (invariants T),
    condExp_mul_of_aestronglyMeasurable_left (F.weight_measurable hT) hp hs,
    F.orthogonal hT] with x hx h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₃, Pi.smul_apply, h₄] at hx
  rw [← h₅]
  exact hx

end Packet
end SpectralThresholds

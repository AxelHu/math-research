import PlanarPins.Packets

/-! Fubini, the exact Gaussian trace formula and monotonicity under dilation and cutoff deletion. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace
namespace Packet

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (P : Packet μ)
    {U V : ℝ} {j k : ℕ}

def dual (j : ℕ) (U : ℝ) (z : Ω) :=
  P.coeff j z * exp (-π*(P.phase z*U)^2)

theorem dual_int (j : ℕ) (U : ℝ) : Integrable (P.dual j U) μ := by
  have hm : Measurable (fun z => exp (-π*(P.phase z*U)^2)) :=
    (measurable_const.mul ((P.phase_meas.mul measurable_const).pow_const 2)).exp
  refine (P.coeff_int j).mul_bdd (c:=1) hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => by
    rw [norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le)
      (sq_nonneg _))

theorem dual_decreasing (hj : j ≤ k) (hv : 0 < V) (hu : V ≤ U) :
    (∫ z, P.dual j U z ∂μ) ≤ ∫ z, P.dual k V z ∂μ := by
  refine integral_mono (P.dual_int j U) (P.dual_int k V) (fun z => ?_)
  refine mul_le_mul (P.coeff_mono hj z) (exp_le_exp.mpr ?_) (exp_pos _).le (P.coeff_nn k z)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr pi_pos.le)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hu _) (sq_nonneg _)

variable [SFinite μ]

theorem formula (j : ℕ) (hu : 0 < U) :
    P.average j U = U*(∫ z, P.dual j U z ∂μ) := by
  let f := fun (r : ℝ) (z : Ω) => (P.coeff j z * wave (P.phase z) r) * gauss U r
  have h : Measurable (Function.uncurry f) := by
    have hm : Measurable (fun x : ℝ × Ω => P.coeff j x.2) := (P.coeff_meas j).comp measurable_snd
    have hp : Measurable (fun x : ℝ × Ω => P.phase x.2) := P.phase_meas.comp measurable_snd
    have ha : Continuous (gauss U) := by unfold gauss;fun_prop
    exact (hm.mul ((measurable_const.mul hp).mul measurable_fst).cos).mul
      (ha.measurable.comp measurable_fst)
  have hi : Integrable (Function.uncurry f) (volume.prod μ) := by
    apply ((gauss_integrable hu).mul_prod (P.coeff_int j)).mono' h.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ⟨r,z⟩ => by
      change ‖P.coeff j z*wave (P.phase z) r*gauss U r‖ ≤ gauss U r * P.coeff j z
      rw [norm_mul,norm_eq_abs (gauss U r),abs_of_pos (gauss_pos U r),mul_comm (gauss U r)]
      exact mul_le_mul_of_nonneg_right (P.dominated j r z) (gauss_pos U r).le
  have he := integral_integral_swap (f:=f) hi
  unfold f at he
  simp_rw [integral_mul_const] at he
  unfold average signal
  rw [he,←integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    dsimp only
    simp_rw [mul_assoc (P.coeff j z),integral_const_mul,transform hu,dual]
    ring

theorem decrease (hj : j ≤ k) (hv : 0 < V) (hu : V ≤ U) :
    P.average j U ≤ U/V * P.average k V := by
  rw [P.formula j (hv.trans_le hu),P.formula k hv,←mul_assoc,div_mul_cancel₀ _ hv.ne']
  exact mul_le_mul_of_nonneg_left (P.dual_decreasing hj hv hu) (hv.trans_le hu).le

theorem delete (hj : j ≤ k) (hu : 0 < U) : P.average j U ≤ P.average k U := by
  simpa only [div_self hu.ne',one_mul] using P.decrease hj hu le_rfl

end Packet
end Trace

end PlanarPins

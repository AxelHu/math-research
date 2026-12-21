import CircleLists.Ordered.ShiftedHS
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! No loss in the frequency integral of the trace weights, even for a non-discrete profile. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

def allowance (ν : Measure ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  ∫ u, Hilbert.lorentz (t-u) * b u ∂ν

theorem radial_integrable : Integrable Hilbert.lorentz volume := by
  unfold Hilbert.lorentz
  simpa only [one_div] using integrable_inv_one_add_sq

theorem radial_int (u : ℝ) : ∫ t, Hilbert.lorentz (t-u) = Real.pi := by
  rw [integral_sub_right_eq_self]
  simp only [Hilbert.lorentz,one_div,integral_univ_inv_one_add_sq]

theorem norm_int (u b : ℝ) :
    (∫ t, ‖Hilbert.lorentz (t-u) * b‖) = Real.pi * ‖b‖ := by
  have he (t : ℝ) : ‖Hilbert.lorentz (t-u) * b‖ = Hilbert.lorentz (t-u) * ‖b‖ := by
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ Hilbert.lorentz (t-u) by
      unfold Hilbert.lorentz
      positivity)]
  simp_rw [he]
  rw [integral_mul_const,radial_int]

variable {ν : Measure ℝ} [SFinite ν] {b : ℝ → ℝ}

theorem joint_int (hb : Integrable b ν) :
    Integrable (fun p : ℝ × ℝ => Hilbert.lorentz (p.1-p.2) * b p.2) (volume.prod ν) := by
  have hm : Measurable (fun p : ℝ × ℝ => Hilbert.lorentz (p.1-p.2)) := by
    unfold Hilbert.lorentz
    fun_prop
  have hn : AEStronglyMeasurable (fun p : ℝ × ℝ => b p.2) (volume.prod ν) :=
    hb.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine (integrable_prod_iff' (hm.aestronglyMeasurable.mul hn)).mpr ⟨?_,?_⟩
  · exact ae_of_all _ (fun u => (radial_integrable.comp_sub_right u).mul_const (b u))
  · change Integrable (fun u => ∫ t, ‖Hilbert.lorentz (t-u) * b u‖) ν
    simp_rw [norm_int]
    exact hb.norm.const_mul _

theorem allowance_integrable (hb : Integrable b ν) : Integrable (allowance ν b) :=
  (joint_int hb).integral_prod_left

theorem allowance_int (hb : Integrable b ν) :
    (∫ t, allowance ν b t) = Real.pi * ∫ u, b u ∂ν := by
  have hh := joint_int hb
  apply (integral_prod _ hh).symm.trans
  rw [integral_prod_symm _ hh]
  simp_rw [integral_mul_const,radial_int]
  rw [integral_const_mul]

end Radial

end CircleLists.Ordered

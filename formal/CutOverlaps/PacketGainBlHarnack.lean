import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! A positive harmonic function grows at most by the usual
Harnack factor. Keep the exact dependence on displacement
in order to control logarithmic variation as well. -/

noncomputable section
open Set Metric Complex InnerProductSpace
namespace DistinctPressure.PacketGain.Localization

variable {c z y w : ℂ} {r R A B : ℝ} {f : ℂ → ℂ}


theorem harnack {h : ℂ → ℝ} (harmonic : HarmonicOnNhd h (closedBall c R))
    (nonnegative : ∀ z ∈ sphere c R, 0 ≤ h z)
    (inside : dist w c < R) :
    h w ≤ (R + dist w c) / (R - dist w c) * h c := by
  have hr := dist_nonneg.trans_lt inside
  let C := (R + dist w c) / (R - dist w c)
  have cont := harmonic.continuousOn.mono sphere_subset_closedBall
  have scalar : CircleIntegrable (C • h) c R :=
    ContinuousOn.circleIntegrable hr.le ((show ContinuousOn (fun _ : ℂ => C) (sphere c R) from continuousOn_const).smul cont)
  have denom : ∀ x ∈ sphere c R, x - c - (w - c) ≠ 0 := by
    intro x hx zero
    have eq : x = w := sub_left_inj.mp (sub_eq_zero.mp zero)
    exact inside.ne (eq ▸ mem_sphere.mp hx)
  have kern : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel c w) • h) c R := by
    apply ContinuousOn.circleIntegrable hr.le
    have kernel : ContinuousOn (Complex.re ∘ herglotzRieszKernel c w) (sphere c R) := by
      rw [herglotzRieszKernel_fun_def]
      fun_prop (disch := assumption)
    exact kernel.smul cont
  have cmp := Real.circleAverage_mono kern scalar (by
    rw [abs_of_pos hr]
    intro x hx
    exact mul_le_mul_of_nonneg_right (by
      unfold C
      rw [dist_eq_norm]
      exact re_herglotzRieszKernel_le hx inside) (nonnegative x hx))
  have center : Real.circleAverage h c R = h c :=
    HarmonicOnNhd.circleAverage_eq (by rw [abs_of_pos hr]; exact harmonic)
  rw [harmonic.circleAverage_re_herglotzRieszKernel_smul inside,
    Real.circleAverage_smul,center] at cmp
  exact cmp

end DistinctPressure.PacketGain.Localization

import PeakCoeff.PhasePressure
import PeakCoeff.TriplingLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Both parity laws for the actual waves of the two-digit Cantor example.
This file starts at the trigonometric sums. No identification of an IFS
dimension with these pressures is assumed or asserted here. -/

noncomputable section
namespace PeakCoeff
open Filter Topology Finset Real

def cantorIntegral (t : ℝ) (m n : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, Real.exp (t * ternarySum m n (2*π*x))

theorem cantor_integral_formula (t : ℝ) (m n : ℕ) :
    cantorIntegral t m n = triplingIntegral t (-((m:ℝ)*(π/2))) n := by
  unfold cantorIntegral triplingIntegral
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  unfold ternarySum triplingWeight triplingAngle
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sub_eq_add_neg]
  ring

theorem cantor_period_two (t : ℝ) (m n : ℕ) :
    cantorIntegral t (m+2) n = cantorIntegral t m n := by
  let f := fun x : ℝ => Real.exp (t * ternarySum (m+2) n (2*π*x))
  have h : Function.Periodic f 1 := by
    have h' : f = triplingWeight t (-(((m+2:ℕ):ℝ)*(π/2))) n := by
      funext x
      unfold f ternarySum triplingWeight triplingAngle
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [sub_eq_add_neg]
      ring
    rw [h']
    exact triplingWeight_periodic _ _ _
  have he : (∫ x in (0:ℝ)..1, f x) = ∫ x in (0:ℝ)..1, f (x+1/2) := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ) (1/2)]
    simpa only [zero_add] using h.intervalIntegral_add_eq 0 (1/2)
  refine he.trans ?_
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  unfold f
  rw [show 2*π*(x+1/2)=2*π*x+π by ring,shift_phase]

theorem cantor_parity (t : ℝ) (m n : ℕ) :
    cantorIntegral t m n = if Even m then triplingIntegral t 0 n
      else triplingIntegral t (-(π/2)) n := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cantor_integral_formula]
  | one => simp [cantor_integral_formula]
  | more m ih _ =>
    rw [cantor_period_two,ih]
    simp [Nat.even_add]

theorem cantor_wave_laws {t : ℝ} (ht : 0 < t) :
    ∃ p q : ℝ, p < q ∧ ∀ m : ℕ,
      Tendsto (fun n : ℕ => Real.log (cantorIntegral t m n) / n)
        atTop (𝓝 (if Even m then q else p)) ∧
      Tendsto (fun n : ℕ => ternaryOptimum m n / n)
        atTop (𝓝 (if Even m then 2 else √2)) := by
  obtain ⟨p,q,hp,hq,hl⟩ := sine_pressure_lt_cosine ht
  refine ⟨p,q,hl,fun m => ⟨?_,ternary_optimum_limit m⟩⟩
  by_cases hm : Even m
  · simp only [cantor_parity,if_pos hm]
    exact hq
  · simp only [cantor_parity,if_neg hm]
    exact hp

end PeakCoeff

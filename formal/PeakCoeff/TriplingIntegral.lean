import PeakCoeff.UnitDistortion
import PeakCoeff.PressureLimit

/-! Existence of the ordinary pressure for the phased cosine under tripling,
with Lebesgue initial distribution on the full unit interval. -/

noncomputable section
namespace PeakCoeff
open Finset Filter Topology

def triplingAngle (ω : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  3^j*(2*Real.pi*x)+ω

def triplingWeight (t ω : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (∑ j ∈ range n, 2*t*Real.cos (triplingAngle ω j x))

def triplingIntegral (t ω : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, triplingWeight t ω n x

theorem triplingWeight_cont (t ω : ℝ) (n : ℕ) : Continuous (triplingWeight t ω n) := by
  unfold triplingWeight triplingAngle
  fun_prop

theorem triplingWeight_periodic (t ω : ℝ) (n : ℕ) :
    Function.Periodic (triplingWeight t ω n) 1 := by
  intro x
  unfold triplingWeight
  congr 1
  apply sum_congr rfl
  intro i _
  have h : triplingAngle ω i (x+1) = triplingAngle ω i x + ((3^i:ℕ):ℝ)*(2*Real.pi) := by
    unfold triplingAngle
    push_cast
    ring
  rw [h,Real.cos_add_nat_mul_two_pi]

theorem triplingWeight_split (t ω : ℝ) (n m : ℕ) (x : ℝ) :
    triplingWeight t ω (n+m) x =
      triplingWeight t ω n x * triplingWeight t ω m (3^n*x) := by
  unfold triplingWeight
  rw [sum_range_add, Real.exp_add]
  congr 2
  apply sum_congr rfl
  intro i _
  have h : triplingAngle ω (n+i) x = triplingAngle ω i (3^n*x) := by
    unfold triplingAngle
    rw [pow_add]
    ring
  rw [h]

theorem tripling_distortion {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) (n : ℕ) (x y : ℝ)
    (hxy : |x-y| ≤ 1/((3^n:ℕ):ℝ)) :
    triplingWeight t ω n x ≤ Real.exp (2*t*Real.pi)*triplingWeight t ω n y := by
  push_cast at hxy
  unfold triplingWeight
  rw [← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add,← sum_sub_distrib]
  have hi (i : ℕ) : 2*t*Real.cos (triplingAngle ω i x) -
      2*t*Real.cos (triplingAngle ω i y) ≤ 3^i*(4*t*Real.pi/3^n) := by
    rw [← mul_sub]
    have h := (le_abs_self _).trans (Real.abs_cos_sub_cos_le (triplingAngle ω i x)
      (triplingAngle ω i y))
    rw [show triplingAngle ω i x-triplingAngle ω i y = 3^i*(2*Real.pi)*(x-y)
        by unfold triplingAngle; ring,abs_mul,abs_of_pos (by positivity : (0:ℝ)<3^i*(2*Real.pi))] at h
    refine (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left hxy (by positivity))) (by positivity : (0:ℝ)≤2*t)).trans_eq ?_
    ring
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  rw [← sum_mul]
  have hgeom := geom_sum_mul (3:ℝ) n
  have h' : (∑ i ∈ range n,(3:ℝ)^i) ≤ 3^n/2 := by linarith
  refine (mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ)≤4*t*Real.pi/3^n)).trans_eq ?_
  field_simp
  ring

theorem tripling_integral_lower {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) (n : ℕ) :
    Real.exp (-(2*t)*n) ≤ triplingIntegral t ω n := by
  let c := Real.exp (-(2*t)*n)
  have h (x : ℝ) : c ≤ triplingWeight t ω n x := by
    apply Real.exp_le_exp.mpr
    have he : -(2*t)*(n:ℝ) = ∑ _ ∈ range n, -(2*t) := by simp [mul_comm]
    rw [he]
    apply sum_le_sum
    intro i _
    simpa only [mul_neg_one] using
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (triplingAngle ω i x)) (by positivity : 0 ≤ 2*t)
  have hi := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const (y:=c)).intervalIntegrable (μ:=MeasureTheory.volume) _ _)
    ((triplingWeight_cont t ω n).intervalIntegrable _ _) (fun x _ => h x)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using hi

theorem tripling_integral_pos {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) (n : ℕ) :
    0 < triplingIntegral t ω n :=
  lt_of_lt_of_le (Real.exp_pos _) (tripling_integral_lower ht ω n)

theorem tripling_integral_mul {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) (n m : ℕ) :
    triplingIntegral t ω (n+m) ≤
    Real.exp (2*t*Real.pi)*triplingIntegral t ω n*triplingIntegral t ω m := by
  have h := unit_distortion _ _ (triplingWeight_cont t ω n) (triplingWeight_cont t ω m)
    (fun _ => (Real.exp_pos _).le) (triplingWeight_periodic t ω m)
    (by positivity : 0 < (3:ℕ)^n) (tripling_distortion ht ω n)
  unfold triplingIntegral
  simp only [triplingWeight_split]
  push_cast at h
  exact h

theorem tripling_pressure_exists {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => Real.log (triplingIntegral t ω n) / n) atTop (𝓝 p) := by
  apply periodic_rate (L:=1) one_pos (K:=2*t) (D:=2*t*Real.pi) _ (by positivity)
  · intro n
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) (tripling_integral_lower ht ω n)
  · intro n m
    simp only [one_mul]
    have H := Real.log_le_log (tripling_integral_pos ht ω (n+m)) (tripling_integral_mul ht ω n m)
    rw [Real.log_mul (mul_pos (Real.exp_pos _) (tripling_integral_pos ht ω n)).ne'
        (tripling_integral_pos ht ω m).ne',
      Real.log_mul (Real.exp_pos _).ne' (tripling_integral_pos ht ω n).ne',Real.log_exp] at H
    linarith
  · intro k hk
    obtain rfl : k=0 := by omega
    exact ⟨0,fun n => by simp⟩

end PeakCoeff

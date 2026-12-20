import PowerRecovery.Tangent

/-! Integrate the pointwise lower bound for a shared reconstruction.
Only finiteness of its two p-th error integrals is required. -/

noncomputable section
namespace PowerRecovery

open MeasureTheory

def FiniteError (p : ℝ) (f a : ℝ → ℝ) : Prop :=
  IntervalIntegrable (fun y => |f y - a y|^p) volume (0 : ℝ) 1

def errorPower (p : ℝ) (f a : ℝ → ℝ) :=
  ∫ y in (0 : ℝ)..1, |f y - a y|^p

theorem IsMix.continuous {f : ℝ → ℝ} (hf : IsMix f) : Continuous f := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := hf
  exact blend_continuous _ _ _ _

variable {p z : ℝ} {f g a : ℝ → ℝ}

theorem loss_bound (hp : 1 ≤ p) (hz : 0 ≤ z) (hf : IsMix f) (hg : IsMix g)
    (hfa : FiniteError p f a) (hga : FiniteError p g a) :
    (2-2*p)*(1/(1+z)) + (52*p) * (moment z g - moment z f) ≤
      (52 : ℝ)^p * (errorPower p g a + errorPower p f a) := by
  have hw := Real.continuous_rpow_const hz
  have hi := hw.intervalIntegrable (0 : ℝ) 1 (μ := volume)
  have hi' : IntervalIntegrable (fun y : ℝ => y^z * g y) volume 0 1 := (hw.mul hg.continuous).intervalIntegrable (0 : ℝ) 1 (μ := volume)
  have hi'' : IntervalIntegrable (fun y : ℝ => y^z * f y) volume 0 1 := (hw.mul hf.continuous).intervalIntegrable (0 : ℝ) 1 (μ := volume)
  unfold errorPower moment
  unfold FiniteError at hfa hga
  erw [add_comm 1 z, ← power_integral hz, ← intervalIntegral.integral_sub hi' hi'',
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi.const_mul _) ((hi'.sub hi'').const_mul _),
    ← intervalIntegral.integral_add hga hfa, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hi.const_mul _).add ((hi'.sub hi'').const_mul _)) ((hga.add hfa).const_mul _)
  intro y hy
  exact point_loss hp (Real.rpow_nonneg hy.1 z) (Real.rpow_le_one hy.1 hy.2 hz) _ _ _

theorem contrast_error (hp : 1 ≤ p) (hz : 0 ≤ z) (hf : IsMix f) (hg : IsMix g)
    (hfa : FiniteError p f a) (hga : FiniteError p g a)
    (h : 1/26 ≤ (1+z) * (moment z g - moment z f)) :
    1 / ((52 : ℝ)^p * (1+z)) ≤ errorPower p g a ∨
    1 / ((52 : ℝ)^p * (1+z)) ≤ errorPower p f a := by
  have ht : 0 < (1+z) := by linarith
  have hl := mul_le_mul_of_nonneg_right (loss_bound hp hz hf hg hfa hga) ht.le
  rw [add_mul, mul_assoc, one_div_mul_cancel ht.ne'] at hl
  by_contra! he
  have hc := mul_le_mul_of_nonneg_left h (show 0 ≤ p by linarith)
  have hd : 0 < (52 : ℝ)^p * (1+z) := by positivity
  linarith only [hc,hl,(lt_div_iff₀ hd).mp he.1,(lt_div_iff₀ hd).mp he.2]

end PowerRecovery

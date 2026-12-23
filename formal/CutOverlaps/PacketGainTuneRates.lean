import CutOverlaps.PacketGainTuneDyadic

/-! For the pressure windows the scale exponents have an
entire square of slack, uniformly in the window index. -/

noncomputable section
open Set Metric CutOverlaps MeasureTheory
namespace DistinctPressure.PacketGain.Localization
open Components Phase Filter

variable {r x y T A p : ℝ} {k l v j n : ℕ} {C : Charts r}
    {I : Type*} [Fintype I]

theorem quadratic (n i : ℕ) :
    (n:ℝ)*n ≤ Scale.resolution (Defect.resolution n i / 8) := by
  have first := first_window n i
  simp only [Defect.resolution,zero_add,pow_one] at first
  have root : (n:ℝ) ≤ Scale.resolution n := by
    rw [Scale.resolution,Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have le := mul_self_le_mul_self (Nat.cast_nonneg _) root
  rw [←sq (Scale.resolution _),← Scale.resolution_square] at le
  refine le.trans (Scale.resolution_mono ?_)
  unfold Defect.resolution
  linarith only [first,Nat.cast_nonneg (α := ℝ) n]

theorem square_rates [Nonempty I] (C : Charts r)
    (small : period v ≤ r/2)
    (hA : 0 < A) (cap : A ≤ (2:ℝ)^p) (card : (Fintype.card I:ℝ) ≤ (2:ℝ)^p)
    (pos : 0 ≤ T)
    (slope : 4+p+T ≤ (n:ℝ)*n)
    (enough : (2:ℝ)^C.steps * 4 * (5+v) ≤ (n:ℝ)*n) (i : ℕ) :
    let x := Defect.resolution n i
    Rates C v (depth (x/4)) (2*depth (x/8)) (2*depth (x/4))
      (tolerance T * mesh I (depth (x/4))) (Scale.radius A (x/8)) := by
  intro x
  have nn : 0 ≤ x := by unfold x Defect.resolution; positivity
  have order : x/8 ≤ x/4 := by linarith only [nn]
  have step : (n:ℝ)*n ≤ Scale.resolution (x/8) := quadratic n i
  refine dyadic C small hA cap card (by linarith) order
    (by linarith only [slope,step,pos]) (slope.trans (step.trans (Scale.resolution_mono order))) ?_
  rw [show x/4 = 2*(x/8) by ring,Scale.resolution_square,sq]
  exact mul_le_mul_of_nonneg_right (enough.trans step) (Scale.resolution_pos _).le

end DistinctPressure.PacketGain.Localization

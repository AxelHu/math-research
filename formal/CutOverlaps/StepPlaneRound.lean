import CutOverlaps.StepPlaneProbe

/-! Rounded physical shifts. A separate rounding of the offset
and of the signal costs at most four mesh units in the two
coordinates together. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical
namespace CutOverlaps.Step.Plane
open Dictionary Cells

open Phase GroupGain

theorem one_axis (L : ℕ) (x y z : ℝ) (r : ℝ) (h : |x+y-z| ≤ r) :
    |(bin L x:ℝ)+bin L y-bin L z| ≤ r / period L + 2 := by
  have hm := div_le_div_of_nonneg_right h (period_pos L).le
  rw [← abs_of_pos (period_pos L),← abs_div,sub_div,add_div,abs_of_pos (period_pos L)] at hm
  have hl (a : ℝ) : (bin L a:ℝ) ≤ a / period L := Int.floor_le _
  have hu (a : ℝ) : a / period L < (bin L a:ℝ)+1 := Int.lt_floor_add_one _
  apply abs_le.mpr
  constructor
  · linarith only [hu x,hu y,hl z,(abs_le.mp hm).1]
  · linarith only [hl x,hl y,hu z,(abs_le.mp hm).2]

theorem room (L : ℕ) (z w t : ℂ) :
    gap (planeBin L z + planeBin L w) (planeBin L t) ≤ 2 * ‖z+w-t‖ / period L + 4 := by
  have a := one_axis L z.re w.re t.re ‖z+w-t‖ (Complex.abs_re_le_norm (z+w-t))
  have b := one_axis L z.im w.im t.im ‖z+w-t‖ (Complex.abs_im_le_norm (z+w-t))
  simp only [gap,planeBin,Prod.fst_add,Prod.snd_add,Int.cast_add]
  rw [mul_div_assoc]
  linarith only [a,b]

theorem rounded_zero (L : ℕ) : planeBin L 0 = 0 := by
  simp [planeBin,bin,Prod.ext_iff]

variable {L d : ℕ} {b r : ℝ} {g : GridPoint → ℝ}

theorem Probe.estimate (hg : Probe d g) (hd : 0 < d) (scale : b / period L = d)
    (fine : 4 ≤ r/4*d) (z w t : ℂ) (close : 2*‖z+w-t‖ ≤ r/4*b) :
    |g (planeBin L z + planeBin L w) - g (planeBin L t)| ≤ r/2 := by
  have near := div_le_div_of_nonneg_right close (period_pos L).le
  rw [mul_div_assoc (r/4),scale] at near
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (d:ℝ))
  exact (hg.2 _ _).trans ((room L z w t).trans (by linarith only [near,fine]))

theorem Probe.distance (hg : Probe d g) (hd : 0 < d) (scale : b / period L = d)
    (fine : 4 ≤ r/4*d) (z t : ℂ) (close : 2*‖z-t‖ ≤ r/4*b) :
    |g (planeBin L z) - g (planeBin L t)| ≤ r/2 := by
  simpa only [rounded_zero,add_zero] using hg.estimate hd scale fine z 0 t
    (by simpa only [add_zero] using close)

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    {μ : Measure X} [IsProbabilityMeasure μ] {x : X → GridPoint}

theorem physical {η : ℝ} (hd : 0 < d) (hb : 0 < b) (scale : b / period L = d)
    (high : η ≤ contrast μ x d) :
    ∃ f, Probe d f ∧ ∃ z : ℂ, ‖z‖ ≤ b ∧
      η ≤ response μ x f (planeBin L z) - response μ x f (planeBin L 0) := by
  obtain ⟨f,pr,h⟩ := has_probe μ x hd high
  have r : bin L b = d := by simp [bin,scale]
  have zero : bin L 0 = 0 := by simp [bin]
  rcases h with a|a
  · refine ⟨f,pr,(b:ℂ),by simp [abs_of_pos hb],?_⟩
    rw [rounded_zero,show planeBin L b = ((d:ℤ),0) by simp [planeBin,r,zero]]
    exact a
  refine ⟨f,pr,(b:ℂ)*Complex.I,by simp [abs_of_pos hb],?_⟩
  rw [rounded_zero,show planeBin L ((b:ℂ)*Complex.I) = (0,(d:ℤ)) by simp [planeBin,r,zero]]
  exact a

end CutOverlaps.Step.Plane

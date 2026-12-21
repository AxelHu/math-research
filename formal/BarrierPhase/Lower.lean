import BarrierPhase.Gain
import BarrierPhase.Recursion

/-!
# From the corrected profile to a genuine lower bound
-/

namespace BarrierPhase

open Real

noncomputable section

def lower (w A b c y : ℝ) := c*exp (-(w+y))*clipped w A b (w+y)

namespace Family

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : Family Ω ι)
  {w A b B c δ : ℝ}

private theorem transformed_loss (w A b c δ y : ℝ) :
    F.P.avg (F.offspring (fun t ↦ lower w A b c (y+t-δ) -
      (Fintype.card ι:ℝ)*lower w A b c (y+t-δ)^2)) =
    c*exp (δ-(w+y))*F.step.Q.avg (fun i ↦
      reward w A b (Fintype.card ι*c) (w+y+F.step.X i-δ)) := by
  rw [← F.weighted (w+y) δ c (reward w A b (Fintype.card ι*c))]
  congr 2
  funext t
  unfold lower reward
  rw [show w+(y+t-δ) = w+y+t-δ by ring]
  ring

theorem val_lower (H : F.step.Lower w A b B (Fintype.card ι*c) δ)
    (hc : 0 < c) (hc' : c*32 ≤ 1) (n : ℕ) (y : ℝ) :
    lower w A b c y ≤ F.val δ n y := by
  have hb (z : ℝ) : 0 ≤ lower w A b c z ∧ lower w A b c z ≤ 1 := by
    rw [lower,mul_assoc]
    exact ⟨mul_nonneg hc.le (mul_nonneg (exp_pos _).le (clipped_nonneg _ _ _ _)),
      (mul_le_mul_of_nonneg_left (clip_bound H.wide H.amp H.pos _) hc.le).trans hc'⟩
  apply F.subsolution hb _ _ n y
  · intro z hz
    have h : ¬ (0 ≤ w+z ∧ w+z ≤ w) := fun h ↦ hz (by linarith [h.2])
    rw [lower,clipped,if_neg h,mul_zero]
  · intro z _ hp
    have hp' : 0 < clipped w A b (w+z) := by
      by_contra! h
      exact (not_le.mpr hp) (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hc.le (exp_pos _).le) h)
    apply le_trans _ (F.next_lower (fun t ↦ hb (z+t-δ)))
    rw [F.transformed_loss]
    calc
      _ = c*exp (δ-(w+z))*(exp (-δ)*clipped w A b (w+z)) := by
        rw [lower,← mul_assoc,mul_assoc c _ (exp (-δ)),← exp_add,show δ-(w+z)+ -δ = -(w+z) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (H.corrected hp') (by positivity)

theorem lower_at_zero (H : F.step.Lower w A b B (Fintype.card ι*c) δ)
    (hc : 0 < c) (hc' : c*32 ≤ 1) {u : Ω} {i : ι}
    (ha : F.a u i = 1) (hb : 2*b ≤ -(F.d u i)) :
    F.P.p u*(c*exp (-w)*b) ≤ F.survival δ 0 := by
  have hx : |F.d u i|+1 ≤ B := H.bound (u,i)
  have h : -B ≤ F.d u i - δ := by linarith [neg_le_abs (F.d u i),H.slow]
  have h' : F.d u i - δ ≤ -(2*b) := by linarith [H.move]
  have hz : 0 ≤ w+(F.d u i-δ) := by linarith [H.pad,H.wide]
  have hz' : w+(F.d u i-δ) ≤ w := by linarith [H.pos]
  have hm : 2*b ≤ min (w+(F.d u i-δ)) (w-(w+(F.d u i-δ))) := by
    apply le_min <;> linarith [H.pad]
  have hk : b ≤ clipped w A b (w+(F.d u i-δ)) :=
    (show b ≤ min (w+(F.d u i-δ)) (w-(w+(F.d u i-δ))) - b by linarith).trans
      (clip_lower H.wide H.amp H.pos hz hz')
  apply F.le_survival
  intro n
  rw [F.val_legal le_rfl]
  apply le_trans _ (F.next_single (g := fun t ↦ F.val δ n (0+t-δ))
    (fun t ↦ F.val_bounds _ _ _) ha)
  simp only [zero_add]
  apply mul_le_mul_of_nonneg_left _ (F.P.nonneg u)
  apply le_trans _ (F.val_lower H hc hc' n _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg hz')) hc.le) hk H.pos (by positivity)

end Family

end

end BarrierPhase

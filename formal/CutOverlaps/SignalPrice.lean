import CutOverlaps.RowSignal

/-! A true hit on a rare event pays the hit probability
times the surprise of that event, up to one bit. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal
open Cells Components

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X O R : Cells Ω} {U V E : Set Ω} {β t : ℝ}

theorem hit_payment (sub : U ⊆ V) (E : Set Ω)
    (rare : μ.real (V ∩ E) ≤ μ.real V * tolerance t) :
    μ.real (U ∩ E) * t ≤ μ.real (U ∩ E) * (bits (μ.real (V ∩ E)) - bits (μ.real V)) := by
  rcases (measureReal_nonneg (μ := μ) (s := U ∩ E)).eq_or_lt with z|w
  · rw [←z,zero_mul,zero_mul]
  have pos := w.trans_le (measureReal_mono (inter_subset_inter sub Subset.rfl))
  have live : 0 < μ.real V := pos.trans_le (measureReal_mono inter_subset_left)
  rw [mul_comm] at rare
  have k := Angles.bits_mono pos rare
  rw [Angles.bits_shift _ live] at k
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr k) w.le

theorem binary (mU : MeasurableSet U) (mE : MeasurableSet E) :
    entropy μ U (flag E mE) (blank Ω) ≤ μ.real U := by
  have list : Lists (flag E mE) (blank Ω) 2 := fun _ =>
    ⟨_,flag_size mE,fun y _ => (flag E mE).finite.mem_toFinset.mpr (mem_range_self y)⟩
  have cost := list.price μ (by decide) mU
  have one : bits (1/(2:ℝ)) = 1 := by
    rw [bits,one_div,Real.log_inv,neg_neg,div_self log_two_pos.ne']
  simpa only [Nat.cast_ofNat,one,mul_one] using cost

theorem event_cost (mU : MeasurableSet U) (mE : MeasurableSet E) (sub : U ⊆ V)
    (rare : μ.real (V ∩ E) ≤ μ.real V * tolerance t) :
    μ.real (U ∩ E)*t ≤ ∫ x in U, score μ V (flag E mE) (blank Ω) x ∂μ := by
  rw [flag_row μ mU mE]
  have upper : μ.real (V ∩ Eᶜ) ≤ μ.real V * tolerance 0 := by
    simpa [tolerance] using (measureReal_mono (μ := μ) (inter_subset_left (s := V) (t := Eᶜ)))
  have other := hit_payment μ sub _ upper
  rw [mul_zero] at other
  exact (hit_payment μ sub E rare).trans (le_add_of_nonneg_right other)

theorem rare (h : X.refines R) (x : Ω) (mE : MeasurableSet E)
    (read : O.refines (flag E mE)) (nt : 0 ≤ t)
    (hit : β * μ.real (X.atPoint x) ≤ μ.real (X.atPoint x ∩ E))
    (price : μ.real (R.atPoint x ∩ E) ≤ μ.real (R.atPoint x) * tolerance t) :
    β*t*μ.real (X.atPoint x) ≤ row μ X O R (X.atPoint x) + μ.real (X.atPoint x) := by
  have test := Signal.gain μ h read x
  have left := (mul_le_mul_of_nonneg_right hit nt).trans
    (event_cost μ (X.meas x) mE (h x) price)
  rw [mul_right_comm] at left
  linarith only [test,left,binary μ (X.meas x) mE]

end CutOverlaps.Signal

import CutOverlaps.PacketGainTuneSchedule

/-! The trial uses three distinct exponents: x for the
coarse label, (2+ζ)x for the fine row, and (2+2ζ)x
for the coordinate mesh. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain.LongRow
open Components Phase Localization

variable {k l n v V N j : ℕ} {x y w ζ s p A C T : ℝ}
    {I : Type*} [Fintype I] [Nonempty I] {D : Charts s}

theorem resolution_step (x y : ℝ) :
    Scale.resolution (x+y) = Scale.resolution x * Scale.resolution y :=
  Real.rpow_add (by norm_num) _ _

theorem subscale (hz : 0 < ζ) (large : 2 ≤ ζ*x) :
    0 ≤ x ∧ ζ*x ≤ (2+ζ)*x ∧ (2+ζ)*x ≤ (2+2*ζ)*x ∧
    Scale.resolution ((2+ζ)*x) * Scale.resolution (ζ*x) =
      Scale.resolution ((2+2*ζ)*x) ∧
    4*Scale.resolution ((2+2*ζ)*x) ≤ Scale.resolution ((2+5*ζ)*x) := by
  have hx := nonneg_of_mul_nonneg_right
    (show 0 ≤ ζ*x by linarith only [large]) hz
  refine ⟨hx,by linarith only [hx],by linarith only [large],?_,?_⟩
  · rw [←resolution_step,show (2+ζ)*x+ζ*x=(2+2*ζ)*x by ring]
  have le := Scale.resolution_mono (show 2+(2+2*ζ)*x ≤ (2+5*ζ)*x by
    linarith only [large])
  rw [resolution_step,show Scale.resolution 2 = 4 by norm_num [Scale.resolution]] at le
  exact le

theorem row_rates (hz : 0 < ζ) (large : 2 ≤ ζ*x)
    (small : period v ≤ s/2) (pos : 0 < A)
    (count : (Fintype.card I:ℝ) ≤ A) (cap : A ≤ (2:ℝ)^p) (nn : 0 ≤ T)
    (fee : 4+p+T ≤ Scale.resolution (ζ*x))
    (room : (2:ℝ)^D.steps*4*(5+v) ≤ Scale.resolution (ζ*x)) :
    Rates D v (depth ((2+2*ζ)*x)) (2*depth ((2+ζ)*x)) (2*depth ((2+2*ζ)*x))
      (tolerance T * mesh I (depth ((2+2*ζ)*x))) (Scale.radius A ((2+ζ)*x)) := by
  obtain ⟨hx,left,right,eq,_⟩ := subscale hz large
  refine dyadic D small pos cap (count.trans cap) (by positivity) right
    (le_trans ?_ (fee.trans (Scale.resolution_mono left)))
    (fee.trans (Scale.resolution_mono (left.trans right))) ?_
  · linarith only [nn]
  rw [←eq,mul_comm]
  exact mul_le_mul_of_nonneg_left room (Scale.resolution_pos _).le

end DistinctPressure.PacketGain.LongRow

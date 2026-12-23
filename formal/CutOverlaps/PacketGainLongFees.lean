import CutOverlaps.PacketGainLongScales

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain.LongRow
open Components Phase Localization

variable {k l n v V N j : ℕ} {x y w ζ s p A C T : ℝ}
    {I : Type*} [Fintype I] [Nonempty I] {D : Charts s}

theorem row_narrow (fee : 2+T+V+N+k ≤ Scale.resolution x) :
    4*(k*tolerance (Scale.resolution x)) ≤ tolerance T ∧
    k*tolerance (Scale.resolution x) ≤ tolerance T*period (V+N) := by
  have le : (k:ℝ)*tolerance (Scale.resolution x) ≤ tolerance (Scale.resolution x-k) := by
    have cap : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast Nat.lt_two_pow_self.le
    exact (mul_le_mul_of_nonneg_right cap (tolerance_pos _).le).trans_eq
      (tolerance_cost _ _)
  refine ⟨(mul_le_mul_of_nonneg_left le (by norm_num)).trans ?_,le.trans ?_⟩
  · rw [show (4:ℝ) = 2^(2:ℕ) by norm_num,tolerance_cost,Nat.cast_ofNat]
    exact tolerance_anti (by linarith only [fee,Nat.cast_nonneg (α := ℝ) V,Nat.cast_nonneg (α := ℝ) N])
  unfold period tolerance
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),Nat.cast_add]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [fee])

omit [Nonempty I] in
theorem pay_probe {M : ℝ} (hz : 0 < ζ) (large : 2 ≤ ζ*x)
    (pos : 0 ≤ C) (cap : C ≤ (2:ℝ)^M)
    (card : (Fintype.card I:ℝ) ≤ (2:ℝ)^p)
    (room : 3+p+M+T+N ≤ Scale.resolution (ζ*x)) :
    ∃ b : ℝ, period (PacketGain.precision ((2+5*ζ)*x)) < b ∧
      (2*Fintype.card I:ℝ)*C*b ≤
        tolerance T*period (depth ((2+2*ζ)*x))*period N := by
  obtain ⟨hx,left,right,_,up⟩ := subscale hz large
  have fee : 2+p+M+0+T+depth ((2+2*ζ)*x)+N ≤
      PacketGain.precision ((2+5*ζ)*x) := by
    rw [PacketGain.precision]
    have low := Nat.lt_floor_add_one (Scale.resolution ((2+5*ζ)*x))
    linarith only [low,up,room.trans (Scale.resolution_mono (left.trans right)),
      depth_le (show 0 ≤ (2+2*ζ)*x by positivity),Scale.resolution_pos ((2+2*ζ)*x)]
  simpa only [Real.rpow_zero,one_mul] using Stage.pay_window pos cap card fee

end DistinctPressure.PacketGain.LongRow

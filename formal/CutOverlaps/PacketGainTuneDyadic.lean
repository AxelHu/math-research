import CutOverlaps.PacketGainBlSample
import CutOverlaps.PacketGainMapsRoom

/-! Two different depths control the component resolution
and mesh crossings. The larger depth also bounds the number
of discarded zeros, for a fixed family of candidates. -/

noncomputable section
open Set Metric CutOverlaps MeasureTheory
namespace DistinctPressure.PacketGain.Localization
open Components Phase Filter

variable {r x y T A p : ℝ} {k l v j n : ℕ} {C : Charts r}
    {I : Type*} [Fintype I]

theorem fine (hA : 0 < A) (card : A ≤ (2:ℝ)^p)
    (room : 2+p+Scale.resolution x ≤ k) :
    4 ≤ (2:ℝ)^k * Scale.radius A x := by
  rw [Scale.radius,←mul_div_assoc,le_div_iff₀ hA,←Real.rpow_natCast,
    ←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left card (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [show (4:ℝ) = 2^(2:ℝ) by norm_num,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [room])

theorem crossing [Nonempty I] (card : (Fintype.card I:ℝ) ≤ (2:ℝ)^p)
    (room : 3+p+T+j < l) :
    4 < (2:ℝ)^l * (tolerance T * mesh I j) := by
  have two : (0:ℝ)<2 := by norm_num
  rw [mesh,←mul_div_assoc,←mul_div_assoc,lt_div_iff₀ (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left card (by norm_num : (0:ℝ) ≤ 4)) ?_
  rw [show (4:ℝ) = 2^(2:ℝ) by norm_num,←Real.rpow_natCast,tolerance,tolerance,
    Nat.cast_add,Nat.cast_one]
  simp only [← Real.rpow_add two]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [room])

theorem dyadic [Nonempty I] (C : Charts r)
    (small : period v ≤ r/2)
    (hA : 0 < A) (cap : A ≤ (2:ℝ)^p) (card : (Fintype.card I:ℝ) ≤ (2:ℝ)^p)
    (pos : 0 ≤ x) (order : x ≤ y)
    (start : 2+p ≤ Scale.resolution x)
    (stop : 4+p+T ≤ Scale.resolution y)
    (room : (2:ℝ)^C.steps * 4 * (5+v) * Scale.resolution x ≤ Scale.resolution y) :
    Rates C v (depth y) (2*depth x) (2*depth y)
      (tolerance T * mesh I (depth y)) (Scale.radius A x) := by
  refine ⟨small,Nat.mul_le_mul_left _ (depth_mono order),crossing card ?_,fine hA cap ?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [stop,depth_ge y]
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [start,depth_ge x]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  refine le_trans ?_ (room.trans (depth_ge y))
  have le := mul_le_mul_of_nonneg_left (depth_le pos)
    (show 0 ≤ (2:ℝ)^C.steps * 2 * (5+v) by positivity)
  linarith only [le]

end DistinctPressure.PacketGain.Localization

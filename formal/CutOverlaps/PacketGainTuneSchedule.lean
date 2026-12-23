import CutOverlaps.PacketGainTuneLinear

/-! Choose the restart length before the precision multiplier
or the separated law. Only the required power exponent,
the cardinality rate and the fixed family of windows enter. -/

noncomputable section
open Set Metric CutOverlaps MeasureTheory
namespace DistinctPressure.PacketGain.Localization
open Components Phase Filter

variable {r x y T A p : ℝ} {k l v j n : ℕ} {C : Charts r}
    {I : Type*} [Fintype I]

variable {B W V J : ℕ} {d m : ℝ}

structure Schedule (C : Charts r) (J : ℕ) (d p m : ℝ) (W V B : ℕ) : Prop where
  power : 3*p + (C.width J:ℝ) + 2 ≤ d*W
  budget : (W:ℝ) + 3*m + 3 ≤ V
  long : V + C.width J ≤ B
  sampled : W ≤ B
  positive : 0 < V

theorem schedule (C : Charts r) (J : ℕ) (hd : 0 < d) (p m : ℝ) :
    ∃ W V B : ℕ, Schedule C J d p m W V B := by
  obtain ⟨W,high⟩ := exists_nat_gt ((3*p + (C.width J:ℝ) + 2)/d)
  obtain ⟨V,hv⟩ := exists_nat_gt ((W:ℝ) + 3*m + 3)
  refine ⟨W,V+1,V+1+C.width J+W,?_,?_,by omega,by omega,Nat.succ_pos _⟩
  · exact (div_le_iff₀' hd).mp high.le
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hv]

namespace Schedule

variable (q : Schedule C J d p m W V B)

include q in
theorem margin (hn : 0 < n) :
    8*(2:ℝ)^(3*n*m)*period (V*n) ≤ period (W*n) := by
  have t : (0:ℝ)<2 := by norm_num
  rw [show (8:ℝ) = 2^(3:ℝ) by norm_num,period,period,tolerance,tolerance,
    Nat.cast_mul,Nat.cast_mul,←Real.rpow_add t,←Real.rpow_add t]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right q.budget (Nat.cast_nonneg n),one]

include q in
theorem mass [Nonempty I] (hn : 0 < n) {i : ℕ} (hi : i ≤ J) {a : ℝ} (ha : d ≤ a)
    (card : (Fintype.card I:ℝ) ≤ (2:ℝ)^(p*n)) :
    (expense C (2*depth (Defect.resolution n i/4)) I:ℝ) *
      (2:ℝ)^(-a*(↑(W*n:ℕ):ℝ)+2*n) ≤ 1/(Fintype.card I:ℝ) := by
  rw [show -a*(↑(W*n:ℕ):ℝ)+2*n = -(a*W*n-2*n) by push_cast; ring]
  refine C.expense_le _ card ?_
  have le : (↑(C.overhead + ⌈Defect.resolution n i/4⌉₊:ℕ):ℝ) ≤ (C.width J:ℝ)*n :=
    by exact_mod_cast C.width_le hn hi
  have pow := q.power.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg W))
  linarith only [le,mul_le_mul_of_nonneg_right pow (Nat.cast_nonneg n)]

include q in
theorem short (hn : 0 < n) {i : ℕ} (hi : i ≤ J)
    {σ : Type*} [Fintype σ] [Nonempty σ] {G : Pressure.Interval.Generators σ}
    {H : Piece G} (room : B*(n:ℝ) ≤ H.cost) :
    Short H (2^C.steps * (2*depth (Defect.resolution n i/4))) (period (V*n)) := by
  apply C.short
  refine le_trans ?_ room
  have e : V*n+C.overhead+⌈Defect.resolution n i/4⌉₊ ≤ B*n := by
    rw [add_assoc]
    refine (Nat.add_le_add_left (C.width_le hn hi) _).trans ?_
    rw [←add_mul]
    exact Nat.mul_le_mul_right _ q.long
  exact_mod_cast e

end Schedule
end DistinctPressure.PacketGain.Localization

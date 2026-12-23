import CutOverlaps.PacketGainTuneDyadic

/-! The same exponent pays for both the number of centers
and the rate of change of the logarithm. -/

noncomputable section
open Set Metric CutOverlaps MeasureTheory
namespace DistinctPressure.PacketGain.Localization
open Components Phase Filter

variable {r x y T A p : ℝ} {k l v j n : ℕ} {C : Charts r}
    {I : Type*} [Fintype I]

def Charts.overhead (C : Charts r) := C.centers.card + C.steps + 5

theorem Charts.cap (C : Charts r) (y : ℝ) :
    (12 + C.centers.card) * (2^C.steps * (2*depth y)) ≤
      2^(C.overhead + ⌈y⌉₊) := by
  have low : C.centers.card ≤ (2:ℕ)^C.centers.card := Nat.lt_two_pow_self.le
  have pos : 1 ≤ (2:ℕ)^C.centers.card := Nat.one_le_pow _ _ (by decide)
  have h : 12 + C.centers.card ≤ 16 * 2^C.centers.card := by omega
  refine (Nat.mul_le_mul_right _ h).trans_eq ?_
  rw [overhead,depth,pow_add,pow_add,pow_add]
  ring

theorem Charts.short (C : Charts r) (y : ℝ)
    {σ : Type*} [Fintype σ] [Nonempty σ] {G : Pressure.Interval.Generators σ}
    {H : Piece G} (room : ((v+C.overhead+⌈y⌉₊:ℕ):ℝ) ≤ H.cost) :
    Short H (2^C.steps*(2*depth y)) (period v) := by
  have budget : ((C.overhead + ⌈y⌉₊:ℕ):ℝ) + v ≤ H.cost := by
    push_cast at room ⊢
    linarith
  have le : 12*(↑(2^C.steps*(2*depth y):ℕ):ℝ) ≤ (2:ℝ)^(C.overhead+⌈y⌉₊) := by
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_add_right 12 C.centers.card)).trans (C.cap y)
  refine ⟨tolerance_anti ?_,?_⟩
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans budget
  refine (mul_le_mul_of_nonneg_right le (tolerance_pos _).le).trans ?_
  rw [tolerance_cost]
  exact tolerance_anti (by linarith only [budget])

theorem Charts.expense_le (C : Charts r) (y : ℝ) [Nonempty I]
    (card : (Fintype.card I : ℝ) ≤ (2:ℝ)^p)
    (room : 3*p+((C.overhead+⌈y⌉₊:ℕ):ℝ) ≤ x) :
    (expense C (2*depth y) I:ℝ) * tolerance x ≤ 1/(Fintype.card I:ℝ) := by
  have cap : (↑(C.centers.card * (2^C.steps * (2*depth y)):ℕ):ℝ) ≤
      (2:ℝ)^((C.overhead+⌈y⌉₊:ℕ):ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_add_left _ 12)).trans (C.cap y)
  rw [le_div_iff₀ (by positivity),expense,Nat.cast_mul,Nat.cast_pow]
  have pos := tolerance_pos x
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) card 2) cap (by positivity) (by positivity))
    pos.le) card (by positivity) (by positivity)).trans ?_
  rw [tolerance,←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  simp only [← Real.rpow_add (by norm_num : (0:ℝ)<2),Nat.cast_ofNat]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [room])

end DistinctPressure.PacketGain.Localization

import CutOverlaps.RungDistance

/-! Choose the last absolute grid scale at which the
gap is at most one quarter of a period. -/

noncomputable section
namespace CutOverlaps.Dictionary.Transfer

theorem last {a : ℝ} {b s B T : ℕ} (nonneg : 0 ≤ a)
    (beyond : b+B < s) (small : (2:ℝ)^s*a ≤ 2^B/4)
    (separated : 1/4 < (2:ℝ)^T*a) :
    ∃ t, b ≤ t ∧ s ≤ t+B ∧ t < T ∧
      1/8 < (2:ℝ)^t*a ∧ a ≤ Narrow.size t := by
  have room : (2:ℝ)^(s-B)*a ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^B)
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega : B ≤ s)]
    linarith only [small]
  have hit : ∃ n : ℕ, 1/4 < (2:ℝ)^n*a := ⟨T,separated⟩
  have upper := Nat.find_min' hit separated
  have found := Nat.find_spec hit
  have above : s-B < Nat.find hit := by
    by_contra! le
    exact found.not_ge ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) le) nonneg).trans room)
  let t := Nat.find hit - 1
  have e : t+1 = Nat.find hit := by unfold t; omega
  have low : (2:ℝ)^t*a ≤ 1/4 :=
    not_lt.mp (Nat.find_min hit (by omega : t < Nat.find hit))
  refine ⟨t,by omega,by omega,by omega,?_,?_⟩
  · rw [←e,pow_succ] at found
    linarith only [found]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^t)
  rw [Narrow.size,Phase.period,Components.tolerance_nat,←mul_div_assoc,←mul_pow]
  norm_num
  exact low

end CutOverlaps.Dictionary.Transfer

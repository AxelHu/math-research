import CutOverlaps.ClockPacketSweep

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

theorem between_ticks {h : ℕ} (Y : Fin (h+1) → ℝ) (R : ℕ)
    (step : ∀ i j : Fin (h+1), j.val ≤ h/2 → j.val = i.val+1 → Y j ≤ Y i + R)
    {x : ℝ} (lo : Y 0 ≤ x) (hi : x ≤ Y (half h)) :
    ∃ i, Y i ≤ x ∧ x ≤ Y i + R := by
  suffices every : ∀ k : ℕ, ∀ hk : k ≤ h/2, x ≤ Y ⟨k,by omega⟩ →
      ∃ i, Y i ≤ x ∧ x ≤ Y i + R from every (h/2) le_rfl hi
  intro k
  induction k with
  | zero =>
    intro _ high
    exact ⟨0,lo,high.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))⟩
  | succ k ih =>
    intro top high
    let i : Fin (h+1) := ⟨k,by omega⟩
    let j : Fin (h+1) := ⟨k+1,by omega⟩
    rcases le_total x (Y i) with next|last
    · exact ih (by omega) next
    exact ⟨i,last,high.trans (step i j top rfl)⟩

def crossing (c R v j : ℕ) (y : ℝ) : Prop :=
  (c:ℝ) ≤ v-y-j ∧ v-y-j ≤ (c:ℝ)+R

theorem cross_scale {c R v j : ℕ} {y u : ℝ} (p : period c ≤ u)
    (x : crossing c R v j y) :
    1 ≤ u*(tolerance y / period v)*period j ∧
    (tolerance y / period v)*period j ≤ (2:ℝ)^(c+R) := by
  have upper : tolerance ((v:ℝ)-y-j) ≤ period c := tolerance_anti x.1
  have lower : period (c+R) ≤ tolerance ((v:ℝ)-y-j) := by
    apply tolerance_anti
    rw [Nat.cast_add]
    exact x.2
  have eq : tolerance ((v:ℝ)-y-j) * (tolerance y / period v)*period j = 1 := by
    unfold period
    rw [←mul_div_assoc,←Grid.tolerance_add,div_mul_eq_mul_div,← Grid.tolerance_add,
      show (v:ℝ)-y-j+y+j = (v:ℝ) by ring,div_self (tolerance_pos _).ne']
  have a : 0 < tolerance y / period v := div_pos (tolerance_pos _) (period_pos _)
  refine ⟨eq.ge.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (upper.trans p) a.le) (period_pos _).le),?_⟩
  apply le_of_mul_le_mul_left _ (period_pos (c+R))
  have b := mul_le_mul_of_nonneg_right lower (mul_nonneg a.le (period_pos j).le)
  rw [←mul_assoc,←mul_assoc,eq] at b
  rw [←mul_assoc]
  refine b.trans ?_
  rw [period,tolerance_nat,one_div,inv_pow,inv_mul_cancel₀ (by positivity)]

end DistinctPressure.PacketGain.Clock

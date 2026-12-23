import CutOverlaps.ClockPacketFinite

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase
open scoped Classical

variable {A C a b d l n D m F t v V j r : ℕ} {β θ τ S σ₀ : ℝ}
variable {K : Set unitInterval} {q : Source K} {N U H L : ℕ} {ρ : ℝ}


theorem affordable
    (reg : Regime σ₀ ρ θ A l n) (big : three+8 ≤ θ*n)
    (width : width q ≤ A*n)
    (typ : Typical q l (l*Clock.width q) n θ) (small : ((A:ℝ)+6)*θ ≤ τ) :
    Reliable q l ((A+1)*l*n) (l*Clock.width q) (τ*l*n) := by
  have cap : l*Clock.width q ≤ A*l*n := by
    rw [Nat.mul_comm A,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ width
  have le : l*Clock.width q + l ≤ (A+1)*l*n := by
    rw [Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add cap (Nat.le_mul_of_pos_right _ reg.size)
  have fee' := fee_upper reg.pos.le big reg.rows reg.size cap
  unfold allowanceAt at fee'
  have e := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) l)) (Nat.cast_nonneg (α := ℝ) n)
  intro F hF
  exact (typ.forward le F hF).trans (by linarith only [fee',e])

theorem integer_size (L : ℕ) (pos : 0 < θ) :
    ∀ᶠ l : ℕ in atTop, (L:ℝ) ≤ θ*l := by
  filter_upwards [nat_large (L/θ)] with l x
  rw [mul_comm]
  exact (div_le_iff₀ pos).mp x

theorem large_multiplier (H : ℕ) (pos : 0 < ρ) :
    ∃ M : ℕ, 1 ≤ M ∧ (H:ℝ)+1 ≤ M*ρ := by
  obtain ⟨a,h⟩ := exists_nat_gt (((H:ℝ)+1)/ρ)
  exact ⟨a+1,by omega,(div_le_iff₀ pos).mp
    (h.le.trans (Nat.cast_le.mpr (Nat.le_succ a)))⟩

end DistinctPressure.PacketGain.Clock

import CutOverlaps.ClockPacketChoose

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase
open scoped Classical

variable {A C a b d l n D m F t v V j r : ℕ} {β θ τ S σ₀ : ℝ}
variable {K : Set unitInterval} {q : Source K} {N U H L : ℕ} {ρ : ℝ}

variable {B : ℝ} {P M w : ℕ}

def totalDepth (A C : ℕ) := A+A+1+(C+2)

theorem step_limit (pw : w ≤ A*n) (pl : L ≤ l)
    (h : D*(b+a) ≤ (C+2)*l*n) :
    l*w+l*w+L*n+D*(b+a) ≤ totalDepth A C*l*n := by
  have v : l*w ≤ A*l*n := by
    rw [Nat.mul_comm A l,Nat.mul_assoc]
    exact Nat.mul_le_mul_left l pw
  unfold totalDepth
  simp only [Nat.add_mul,Nat.one_mul]
  simp only [Nat.add_mul] at h
  have u := Nat.mul_le_mul_right n pl
  omega

theorem step_room (deep : ((H:ℝ)+1) ≤ M*ρ) (pw : ρ*n ≤ w) (pl : L ≤ l) :
    H*l*n+L*n ≤ l*w + M*(l*w) := by
  have left := mul_le_mul_of_nonneg_right deep (Nat.cast_nonneg (α := ℝ) n)
  have right := mul_le_mul_of_nonneg_left pw (Nat.cast_nonneg (α := ℝ) M)
  have a : (H+1)*n ≤ M*w := by
    have h : ((H:ℝ)+1)*n ≤ M*(w:ℝ) := by linarith only [left,right]
    exact_mod_cast h
  have g := Nat.mul_le_mul_left l a
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm l H,
    Nat.mul_left_comm l M] at g
  have u := Nat.mul_le_mul_right n pl
  omega

theorem finishing (pl : 0 < l) (eq : (C+1)*l*n ≤ v)
    (large : 0 < B) (fine : B * period n ≤ 1) :
    B * period v ≤ period (C*l*n) := by
  have g : C*l*n + n ≤ v := by
    rw [Nat.succ_mul,Nat.add_mul] at eq
    have a := Nat.le_mul_of_pos_left n pl
    omega
  have e : period v ≤ period (C*l*n+n) := tolerance_anti (by exact_mod_cast g)
  rw [split_period] at e
  apply (mul_le_mul_of_nonneg_left e large.le).trans
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (period_pos _).le fine

theorem long_enough (pos : 0 < ρ) (large : 0 < B) :
    ∀ᶠ n : ℕ in atTop, 8 ≤ ρ*n ∧ B*period n ≤ 1 := by
  filter_upwards [period_small (by positivity : 0 < 1/B),nat_large (8/ρ)] with n a b
  exact ⟨by rw [mul_comm]; exact (div_le_iff₀ pos).mp b,
    by rw [mul_comm]; exact (le_div_iff₀ large).mp a⟩

end DistinctPressure.PacketGain.Clock

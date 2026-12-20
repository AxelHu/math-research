import RealMultipliers.Schedule

/-! A full batch and its repetitions achieve the required size bounds. -/
noncomputable section
namespace RealMultipliers.Example
open Letter Keys Blocks Finset
variable {r b c : ℝ} {ℓ m D : ℕ}

theorem swaps_repeat {ι : Type*} {u v : List ι} {s : ℕ} (h : Swaps s u v) (n : ℕ) :
    Swaps (n*s) (copies u n) (copies v n) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact Swaps.refl _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact h.append ih

theorem slot_cost (hr : 0 < r) (hs : r < 1) (hD : ℓ+3 ≤ D*m) (n : ℕ) :
    (((n * (2 * 2^m)) : ℕ) : ℝ) * (ℓ+3 : ℕ) * r^(ℓ+3) ≤
      D * (n * budget r ℓ m) := by
  have hk : ((ℓ+3 : ℕ) : ℝ) ≤ (D:ℝ)*m := by exact_mod_cast hD
  have hj := pow_le_pow_of_le_one hr.le hs.le (show ℓ+2 ≤ ℓ+3 by omega)
  have he := mul_le_mul hk hj (pow_nonneg hr.le _) (by positivity)
  apply le_trans (b := (((n * (2 * 2^m)) : ℕ) : ℝ) * ((D:ℝ)*m*r^(ℓ+2)))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  · unfold budget
    push_cast
    exact le_of_eq (by ring)

theorem length_cost (hr : 0 < r) (hs : r < 1) (hD : ℓ+3 ≤ D*m) (n : ℕ) :
    ((copies (padded R F G ℓ (range m) false) n).length : ℝ) * r^(ℓ+3) ≤
      6 * (D * (n * budget r ℓ m)) := by
  have hl := (padded_certificate R F G ℓ (range m)).1
  simp only [card_range] at hl
  have hq : 1 ≤ 2 * 2^m := Nat.succ_le_of_lt (by positivity)
  have ht : (copies (padded R F G ℓ (range m) false) n).length ≤
      6 * (n * (2 * 2^m)) * (ℓ+3) := by
    rw [copies_length, hl]
    have hb : 2*(ℓ+3) + (4*ℓ+9)*(2*2^m) ≤ 6*(2*2^m)*(ℓ+3) := by
      nlinarith
    apply (Nat.mul_le_mul_right n hb).trans
    exact le_of_eq (by ring)
  have hv := Nat.cast_le (α := ℝ) |>.mpr ht
  apply (mul_le_mul_of_nonneg_right hv (pow_nonneg hr.le _)).trans
  convert mul_le_mul_of_nonneg_left (slot_cost hr hs hD n) (by norm_num : (0:ℝ) ≤ 6)
    using 1
  push_cast
  ring

def unitGain (r b c : ℝ) : ℝ := b^2*(1-r)*c^2/32

theorem Parameters.unit_pos (A : Parameters r b c) : 0 < unitGain r b c := by
  have hb := A.first
  have hc := A.second
  have hd := sub_pos.mpr A.small
  unfold unitGain
  positivity

theorem Parameters.batch_bound (A : Parameters r b c) (hm : 0 < m) (hℓ : m ≤ ℓ)
    (hguard : 4*r^(ℓ+3) ≤ unitGain r b c) :
    Gain r b c (padded R F G ℓ (range m) false) (padded R F G ℓ (range m) true)
      (unitGain r b c * budget r ℓ m) := by
  have hS : ∀ i : range m, i.val < ℓ := fun i => lt_of_lt_of_le (mem_range.mp i.property) hℓ
  have h := A.padded_gain hS
  rw [card_range] at h
  have hr := A.pos
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he := hguard.trans (le_mul_of_one_le_left A.unit_pos.le hm')
  have ht := mul_le_mul_of_nonneg_right he
    (show 0 ≤ (2*(2:ℝ)^m) * r^(ℓ+2) by positivity)
  apply h.mono
  unfold unitGain budget at *
  rw [show 2*ℓ+5 = (ℓ+3)+(ℓ+2) by omega, pow_add r (ℓ+3)]
  linarith

end RealMultipliers.Example

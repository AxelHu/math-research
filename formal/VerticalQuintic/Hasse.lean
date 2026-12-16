import Mathlib.Data.Nat.Choose.Lucas

/-! The coefficient of the Hasse derivative at a fourth-power term,
including the factor of four *before* taking residue. -/

namespace VerticalQuintic

theorem odd_lane (j r : ℕ) :
    Nat.choose (2^r*(j+1)-1) (2^r-1) ≡ 1 [MOD 2] := by
  induction r with
  | zero => simp; exact Nat.ModEq.refl _
  | succ r ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p:=2) (n:=2^(r+1)*(j+1)-1) (k:=2^(r+1)-1)
    rw [pow_succ', mul_assoc] at h ⊢
    have h1 : 0 < 2^r*(j+1) := by positivity
    have h2 : 0 < (2:ℕ)^r := by positivity
    rw [show (2*(2^r*(j+1))-1)%2 = 1 by omega, show (2*2^r-1)%2=1 by omega,
      show (2*(2^r*(j+1))-1)/2=2^r*(j+1)-1 by omega,
      show (2*2^r-1)/2=2^r-1 by omega, Nat.choose_self, one_mul] at h
    exact h.trans ih

theorem exact_binomial (j r : ℕ) :
    Nat.choose (2^r*(j+1)) (2^r) =
      (j+1)*Nat.choose (2^r*(j+1)-1) (2^r-1) := by
  have h1 : 0 < 2^r*(j+1) := by positivity
  have h2 : 0 < (2:ℕ)^r := by positivity
  have h := Nat.add_one_mul_choose_eq (2^r*(j+1)-1) (2^r-1)
  rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at h
  apply Nat.eq_of_mul_eq_mul_left h2
  rw [mul_comm (2^r) (Nat.choose _ _), ← h, mul_assoc]

theorem divided_binomial (j r : ℕ) :
    4 ∣ Nat.choose (4*2^r*j) (2^r) ∧
    Nat.choose (4*2^r*j) (2^r) / 4 ≡ j [MOD 2] := by
  cases j with
  | zero =>
    rw [mul_zero, Nat.choose_eq_zero_of_lt (by positivity : (0:ℕ) < 2^r)]
    exact ⟨dvd_zero _, Nat.ModEq.refl _⟩
  | succ j =>
    have h := exact_binomial (4*(j+1)-1) r
    have k := odd_lane (4*(j+1)-1) r
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 4*(j+1))] at h k
    rw [show 4*2^r*j.succ = 2^r*(4*(j+1)) by rw [Nat.succ_eq_add_one]; ring, h, mul_assoc 4,
      Nat.mul_div_cancel_left _ (by decide : (0:ℕ)<4)]
    exact ⟨dvd_mul_right _ _, by simpa using Nat.ModEq.mul_left (j+1) k⟩

end VerticalQuintic

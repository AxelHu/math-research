import RealMultipliers.Slot
import RealMultipliers.RealSegment

/-! A guard contributes a controlled error in the logarithm at every
nonnegative real input in the segment. -/
noncomputable section
namespace RealMultipliers.Example
open Keys
variable {r b c P y z q : ℝ} {S : Finset ℕ} {ℓ : ℕ}

theorem guard_log (hP : 0 < P) (hp : P ≤ 1) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |Real.log (1+P*(y+q*z)) - Real.log (1+P*y)| ≤ q := by
  have h1 : 0 < 1+P*y := by positivity
  have h2 : 0 < 1+P*(y+q*z) := by positivity
  have hle : 1+P*y ≤ 1+P*(y+q*z) := by gcongr; exact le_add_of_nonneg_right (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h1 hle)), ← Real.log_div h2.ne' h1.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos h2 h1)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ h1]
  have hqz := mul_le_of_le_one_right hq hz'
  have h3 := mul_le_of_le_one_left (mul_nonneg hq hz) hp
  linarith [show 0 ≤ q*(P*y) by positivity]

def model (r b c : ℝ) (ℓ : ℕ) (e : Bool) (x : Key S) : ℝ :=
  ((4*ℓ+9 : ℕ) : ℝ) * Real.log r - 2*Real.log (1 + pole r b ℓ x * base r c e x)

theorem model_difference (r b c : ℝ) (ℓ : ℕ) (x : Key S) :
    model r b c ℓ false x - model r b c ℓ true x = leading r b c ℓ S x := by
  rcases x with ⟨s,t⟩
  have h0 : keyed false t = t := rfl
  have h1 : keyed true t = fun i => !(t i) := rfl
  cases s <;> simp [model, leading, pole, base, marker, shift, h0, h1, Masks.observable,
    CrossRatio.delta, CrossRatio.entry] <;> ring

namespace Parameters
variable (A : Parameters r b c)
include A

theorem slot_error (hS : ∀ i : S, i.val < ℓ) (e : Bool) (x : Key S)
    {p : ℂ} (hp : p ∈ segment) :
    |score (maps r b c) p (slot ℓ e x) - model r b c ℓ e x| ≤ 2*r^(2*ℓ+5) := by
  obtain ⟨z, ⟨hz,hz'⟩, rfl⟩ := hp
  have hr := A.pos
  have hbase := A.base_nonnegative e x
  obtain ⟨hP, hp'⟩ := A.pole_bounds hS x
  have he := guard_log hP hp' hbase (pow_nonneg hr.le (2*ℓ+5)) hz hz'
  rw [score, A.slot_derivative hS e x hz, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < r^(4*ℓ+9)/(1 + pole r b ℓ x *
      (base r c e x + r^(2*ℓ+5)*z))^2 by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, model, abs_le]
  push_cast
  constructor <;> linarith [abs_le.mp he]

theorem slot_pair (hS : ∀ i : S, i.val < ℓ) (x : Key S) {p q : ℂ}
    (hp : p ∈ segment) (hq : q ∈ segment) :
    |(score (maps r b c) p (slot ℓ false x) - score (maps r b c) q (slot ℓ true x)) -
      leading r b c ℓ S x| ≤ 4*r^(2*ℓ+5) := by
  rw [← model_difference, abs_le]
  constructor <;> linarith [abs_le.mp (A.slot_error hS false x hp),
    abs_le.mp (A.slot_error hS true x hq)]

end Parameters
end RealMultipliers.Example

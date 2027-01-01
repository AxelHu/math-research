import PNNoise
import Mathlib.Tactic.FieldSimp

/-! # Control of the frequency by a finite initial product -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

namespace Noise
variable {b : ℕ} (D : Noise b)

def envelope (F : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ F t) ∧ (∀ t, F t ≤ 1) ∧ (∀ t, F (b*t) ≤ D.phi t * F t)

theorem leading (F : ℝ → ℝ) (h : D.envelope F) (n : ℕ) (x : ℝ) :
    F ((b:ℝ)^n*x) ≤ D.test n x := by
  induction n with
  | zero => simpa [D.test_zero] using h.2.1 x
  | succ n ih =>
    rw [pow_succ',mul_assoc,D.test_step,mul_comm (D.test n x)]
    exact (h.2.2 _).trans (mul_le_mul_of_nonneg_left ih (D.nonneg _))

/-- The tail law need not be stationary. The inequality only uses
uniform upper bounds on the individual digit characteristic functions. -/
theorem mixed (G : ℕ → ℝ → ℝ)
    (unit : ∀ j x, G j x ≤ 1)
    (loss : ∀ j x, G j (b*x) ≤ D.phi x * G (j+1) x)
    (m n : ℕ) (x : ℝ) : G m ((b:ℝ)^n*x) ≤ D.test n x := by
  induction n generalizing m with
  | zero => simpa [D.test_zero] using unit m x
  | succ n ih =>
    rw [pow_succ',mul_assoc,D.test_step,mul_comm (D.test n x)]
    exact (loss m _).trans (mul_le_mul_of_nonneg_left (ih _) (D.nonneg _))

end Noise

namespace Pair
variable (p : Pair)

def gap (i j : ℕ) := p.h * (p.c^i - p.c^j)

def relative (i j : ℕ) : ℝ := p.lead i * (1 - 1 / (p.c:ℝ)^(i-j))

theorem other : (1:ℝ) < p.c := by exact_mod_cast p.hc

theorem height_identity {i j : ℕ} (hj : j ≤ i) :
    (p.b:ℝ)^p.top i * p.relative i j = p.gap i j := by
  have h0 := pow_pos p.base_pos (p.top i)
  have hc := pow_pos (lt_trans zero_lt_one p.other) (i-j)
  have hc' := Nat.pow_le_pow_right (Nat.zero_lt_of_lt p.hc) hj
  rw [relative, ← mul_assoc, lead, mul_div_cancel₀ _ h0.ne', gap,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hc']
  push_cast
  have powid : (p.c:ℝ)^i = (p.c:ℝ)^j * (p.c:ℝ)^(i-j) := by
    rw [← pow_add,Nat.add_sub_of_le hj]
  rw [powid]
  field_simp

theorem relative_mem {i j : ℕ} (hj : j < i) :
    p.relative i j ∈ p.Space := by
  have h2 : (2:ℝ) ≤ (p.c:ℝ)^(i-j) := by
    exact_mod_cast Nat.one_lt_pow (Nat.sub_ne_zero_of_lt hj) p.hc
  have hm : 1 / (p.c:ℝ)^(i-j) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  have hp := p.lower i
  have hc : 0 ≤ 1 / (p.c:ℝ)^(i-j) := by positivity
  rw [relative]
  constructor
  · nlinarith
  · nlinarith [p.upper i]

theorem close_relative {r : ℝ} (hr : 0 < r) :
    ∃ J : ℕ, ∀ i j : ℕ, j+J ≤ i → |p.lead i - p.relative i j| < r := by
  obtain ⟨J,h⟩ := pow_unbounded_of_one_lt ((p.b:ℝ)/r) p.other
  refine ⟨J,fun i j hj => ?_⟩
  have hk : (p.c:ℝ)^J ≤ (p.c:ℝ)^(i-j) :=
    pow_le_pow_right₀ p.other.le (by omega)
  have hpos := pow_pos (lt_trans zero_lt_one p.other) (i-j)
  rw [relative,show p.lead i - p.lead i * (1 - 1 / (p.c:ℝ)^(i-j)) =
       p.lead i / (p.c:ℝ)^(i-j) by ring]
  rw [abs_of_nonneg (div_nonneg (le_trans zero_le_one (p.lower i)) hpos.le)]
  exact (div_lt_iff₀ hpos).mpr ((p.upper i).trans_lt
    ((div_lt_iff₀' hr).mp (h.trans_le hk)))

end Pair

end Normality

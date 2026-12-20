import WeightedSpectrum.FourTrial
import WeightedSpectrum.FourExample

/-! The concrete high and low insertion codes. Arithmetic on the
potentially very large radix is done symbolically. -/

noncomputable section
namespace WeightedSpectrum.Four
open Letter

structure Marker (S : System) (p : Law) (b : ℝ) (m : ℕ) where
  e : Letter
  r : ℕ
  q : ℕ
  pos : 0 < r
  le : r ≤ q
  odd : Nat.Coprime r 2
  coprime : Nat.Coprime r q
  room : 4*m ≤ q
  formula : ∀ x, S.letter e x = r*x/q
  neutral : ∀ j, p.prob (bit j) = b

namespace Marker
variable {S : System} {p : Law} {b : ℝ} {m : ℕ} (A : Marker S p b m)

def code : Code S p (m+1) where
  r := A.r
  D := A.q*2^m
  digits := choices A.r A.q m
  prob := b^m * p.prob A.e
  den := Nat.mul_pos (A.pos.trans_le A.le) (by positivity)
  coprime := A.coprime.mul_right (A.odd.pow_right m)
  bound := fun _ hz => choices_lt A.pos A.le hz
  spelling := fun _ hz =>
    S.block_realization (A.pos.trans_le A.le) A.formula A.neutral hz

theorem cardinal : m * 2^m ≤ 4 * A.code.digits.card :=
  choices_card A.pos A.le A.coprime A.odd A.room

theorem time :
    A.code.time = m * Real.log 2 + Real.log A.q - Real.log A.r := by
  have hr : (0 : ℝ) < A.r := by exact_mod_cast A.pos
  have hq : (0 : ℝ) < A.q := by exact_mod_cast A.pos.trans_le A.le
  change -Real.log ((A.r : ℝ) / ↑(A.q * 2^m : ℕ)) = _
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_div hr.ne' (by positivity),
    Real.log_mul hq.ne' (by positivity), Real.log_pow]
  ring

theorem cost :
    A.code.cost = m * (-Real.log b) - Real.log (p.prob A.e) := by
  have hb : 0 < b := (p.pos (bit 0)).trans_eq (A.neutral 0)
  change -Real.log (b^m * p.prob A.e) = _
  rw [Real.log_mul (by positivity) (p.pos _).ne', Real.log_pow]
  ring

end Marker

namespace Example

def H : Marker model law (pM/2) m where
  e := high
  r := model.a
  q := model.b
  pos := by decide
  le := by decide
  odd := by decide
  coprime := by decide
  room := by rw [m_val]; decide
  formula := fun _ => rfl
  neutral := fun _ => rfl

def L : Marker model law (pM/2) m where
  e := low
  r := 1
  q := model.a
  pos := by decide
  le := by decide
  odd := by decide
  coprime := by decide
  room := by rw [m_val]; decide
  formula := by intro x; simp
  neutral := fun _ => rfl

theorem count (A : Marker model law (pM/2) m) :
    2^(m+20) ≤ A.code.digits.card := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 by decide)
  refine le_trans ?_ A.cardinal
  rw [pow_add, mul_comm (2^m), ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by rw [m_val]; decide)

theorem count_pos (A : Marker model law (pM/2) m) :
    0 < A.code.digits.card :=
  lt_of_lt_of_le (pow_pos (by decide) _) (count A)

theorem log_count (A : Marker model law (pM/2) m) :
    ((m : ℝ)+20) * Real.log 2 ≤ Real.log A.code.digits.card := by
  have bound : (2 : ℝ)^(m+20) ≤ A.code.digits.card := by exact_mod_cast count A
  have h := Real.log_le_log (by positivity) bound
  rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at h
  exact h

end Example
end WeightedSpectrum.Four

module

public import OrderedGluing.Residues

@[expose] public section

/-!
# Inner products of cyclic power phases

The normalized inner product of two columns is a unit scalar times
a convex combination of 1 and z^n. The mixing proportion depends
only on the column difference.
-/

noncomputable section
open scoped ComplexConjugate
namespace OrderedPhases.Power.Residues

variable {n : ℕ} [NeZero n]

def symbol (z : Circle) (x : ZMod n) := (↑(z ^ x.val) : ℂ)
def table (z : Circle) (x t u : ZMod n) := symbol z (x + (t + u))

theorem translated (z : Circle) (a r : ZMod n) :
    symbol z (a+r) * conj (symbol z a) * (↑(z^n) : ℂ) =
      symbol z r * (if a.val < n-r.val then (↑(z^n) : ℂ) else 1) := by
  have h : symbol z (a+r) * conj (symbol z a) * (↑(z^n) : ℂ) =
      (↑(z^((a+r).val+n) * (z^a.val)⁻¹) : ℂ) := by
    rw [symbol, symbol, ← Circle.coe_inv_eq_conj, mul_right_comm,
      ← Circle.coe_mul, ← Circle.coe_mul, ← pow_add]
  rw [h]
  split
  next he =>
    rw [ZMod.val_add_of_lt (by omega : a.val + r.val < n),
      show a.val + r.val + n = (r.val+n)+a.val by omega, pow_add,
      mul_inv_cancel_right, pow_add, Circle.coe_mul, symbol]
  next he =>
    rw [← ZMod.val_add_val_of_le (by omega : n ≤ a.val + r.val),
      Nat.add_comm, pow_add, mul_inv_cancel_right, mul_one, symbol]

theorem gram_count (z : Circle) (x u v : ZMod n) :
    n * gram (uniform n) (table z x) u v * (↑(z^n) : ℂ) =
      symbol z (u-v) * (((n : ℂ) - (u-v).val) * (↑(z^n) : ℂ) + (u-v).val) := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he (f : ZMod n → ℂ) :
      n * average (uniform n) f = ∑ i, f i := by
    rw [average, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← mul_assoc]
    simp [uniform, hn]
  rw [gram, he, Finset.sum_mul, ← carry_count, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft (x+v)) _ _ ?_
  intro t
  simp only [table, Equiv.coe_addLeft]
  rw [show x+(t+u) = x+v+t+(u-v) by ring, show x+(t+v) = x+v+t by ring, translated]
  rfl

theorem norm_line (w : Circle) (m r : ℝ) :
    ‖((m:ℂ)-r) * (w:ℂ) + r‖^2 = m^2 - r*(m-r)*chord w^2 := by
  rw [← Complex.normSq_eq_norm_sq, chord_eq]
  have hw := Circle.normSq_coe w
  simp [Complex.normSq_apply] at hw ⊢
  linear_combination (m-r)^2 * hw

theorem gram_norm (z : Circle) (x u v : ZMod n) :
    (n:ℝ)^2 * ‖gram (uniform n) (table z x) u v‖^2 =
      (n:ℝ)^2 - ((u-v).val:ℝ) * ((n:ℝ)-(u-v).val) * chord (z^n)^2 := by
  have h := congrArg (fun t : ℂ => ‖t‖^2) (gram_count z x u v)
  have hw := norm_line (z^n) n (u-v).val
  simp only [Complex.ofReal_natCast] at hw
  simp only [symbol, norm_mul, Circle.norm_coe, mul_one, one_mul, Complex.norm_natCast,
    mul_pow] at h
  exact h.trans hw

end OrderedPhases.Power.Residues

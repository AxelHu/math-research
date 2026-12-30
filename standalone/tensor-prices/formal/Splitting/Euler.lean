module
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The Euler form of a four-step chain with cube-zero differential

All arithmetic is integral. The leading principal forms are obtained by
setting unused pairs to zero. The integer squares below come from symmetric
elimination, clearing denominators before the final identity.
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


abbrev Weight := ℤ × ℤ

/-- Euler pairing on the two simple degrees of a graded string. -/
def euler (x y : Weight) : ℤ :=
  x.1 * y.1 - x.1 * y.2 + x.2 * y.2

/-- Four consecutive factors of the filtration. -/
def form (x y z w : Weight) : ℤ :=
  euler x x + euler y (x+y) + euler z (x+y+z) + euler w (x+y+z+w)

theorem square_expansion (a b c d e f g h : ℤ) :
    48 * form (a,b) (c,d) (e,f) (g,h) =
      12 * (2*a - b + c + e + g)^2 +
      4 * (3*b - c + 2*d - e + 2*f - g + 2*h)^2 +
      2 * (4*c - 2*d + e + f + g + h)^2 +
      6 * (2*d - e + f - g + h)^2 +
      6 * (2*e - f + h)^2 +
      2 * (3*f - 2*g + h)^2 +
      4 * (2*g - h)^2 +
      12 * h^2 := by
  simp only [form, euler, Prod.fst_add, Prod.snd_add]
  ring

theorem form_nonneg (x y z w : Weight) : 0 ≤ form x y z w := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  obtain ⟨e,f⟩ := z
  obtain ⟨g,h⟩ := w
  have hpos : 0 ≤ 48 * form (a,b) (c,d) (e,f) (g,h) := by
    rw [square_expansion]
    positivity
  omega

theorem form_zero (x y z w : Weight) (hz : form x y z w = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  obtain ⟨e,f⟩ := z
  obtain ⟨g,h⟩ := w
  have eq := square_expansion a b c d e f g h
  rw [hz, mul_zero] at eq
  have le₁ := sq_nonneg (2*a - b + c + e + g)
  have le₂ := sq_nonneg (3*b - c + 2*d - e + 2*f - g + 2*h)
  have le₃ := sq_nonneg (4*c - 2*d + e + f + g + h)
  have le₄ := sq_nonneg (2*d - e + f - g + h)
  have le₅ := sq_nonneg (2*e - f + h)
  have le₆ := sq_nonneg (3*f - 2*g + h)
  have le₇ := sq_nonneg (2*g - h)
  have le₈ := sq_nonneg h
  have : (2*a - b + c + e + g)^2 = 0 ∧
      (3*b - c + 2*d - e + 2*f - g + 2*h)^2 = 0 ∧
      (4*c - 2*d + e + f + g + h)^2 = 0 ∧
      (2*d - e + f - g + h)^2 = 0 ∧
      (2*e - f + h)^2 = 0 ∧ (3*f - 2*g + h)^2 = 0 ∧
      (2*g - h)^2 = 0 ∧ h^2 = 0 := by omega
  simp only [sq_eq_zero_iff] at this
  simp only [Prod.mk_eq_zero]
  omega

end
end PhasePrices.Splitting

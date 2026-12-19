import PlaneDiagonals.Balance

/-! A single square identity treats all three residue cases at once. -/
open Finset LineArrangementCutoff

namespace PlaneDiagonals

def mass (e q : ℕ) : ℤ := (e : ℤ) * (e - (1 : ℤ)) - 2 * q

theorem square (D e q h m : ℕ) (hD : D + m + 4 = 2 * e) :
    4 * balance D e (mass e q) h =
      ((D : ℤ) + 1 - 2 * h)^2 + 8 * q - ((m : ℤ) + 3)^2 := by
  have hm : (m : ℤ) = 2 * e - D - 4 := by omega
  unfold balance mass
  rw [hm]
  ring

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {D : ℕ} {a : ι → ℕ} {P : Graph ι → Prop}

theorem Rules.cutoff (R : Rules D a P) (m q : ℕ)
    (T : Total a P (mass (Fintype.card ι) q)) (hD : D + m + 4 = 2 * Fintype.card ι) :
    q ≤ (m + 2) * (m + 4) / 8 := by
  by_contra! hq
  have hx : ((m : ℤ) + 2) * ((m : ℤ) + 4) < 8 * q := by
    exact_mod_cast (show (m + 2) * (m + 4) < 8 * q by omega)
  have hy : ((m : ℤ) + 3)^2 ≤ 8 * q := by
    have hh := Int.add_one_le_of_lt hx
    linarith
  have hpos (i : ℕ) (hi : i ≤ D / 2) :
      0 < balance D (Fintype.card ι) (mass (Fintype.card ι) q) i := by
    have hz : 0 < ((D : ℤ) + 1 - 2 * i)^2 := pow_pos (by omega) _
    linarith [square D (Fintype.card ι) q i m hD]
  have := R.obstruction T (D / 2) hpos
  omega

end PlaneDiagonals

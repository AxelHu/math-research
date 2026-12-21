import PhaseScales.Height
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The two reductions of the quadratic order

For sufficiently small height the reductions vanish simultaneously.
A separate norm-residue hypothesis governs the quadratic characters.
-/

namespace PhaseScales

variable {p : ℕ}

/-- A specialization of the integral order, labelled by the image of √2. -/
def reduceTwo {t : ZMod p} (ht : t ^ 2 = 2) : OrderTwo →+* ZMod p :=
  Zsqrtd.lift (d := 2) ⟨t, by rw [← pow_two, ht]; simp⟩

theorem reduceTwo_apply {t : ZMod p} (ht : t ^ 2 = 2) (x : OrderTwo) :
    reduceTwo ht x = x.re + x.im * t := Zsqrtd.lift_apply_apply _ _

theorem neg_root {t : ZMod p} (ht : t ^ 2 = 2) : (-t) ^ 2 = 2 := by
  rw [neg_sq, ht]

theorem norm_product {t : ZMod p} (ht : t ^ 2 = 2) (x : OrderTwo) :
    reduceTwo ht x * reduceTwo (neg_root ht) x = ↑x.norm := by
  rw [reduceTwo_apply, reduceTwo_apply, Zsqrtd.norm_def]
  push_cast
  calc
    _ = (x.re : ZMod p) ^ 2 - x.im ^ 2 * (t ^ 2) := by ring
    _ = _ := by rw [ht]; ring

private theorem nonsquare_two (n : ℤ) : 2 ≠ n * n := by
  by_cases h : n ≤ -2
  · nlinarith
  by_cases h' : 2 ≤ n
  · nlinarith
  have : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl | rfl <;> decide

/-- No nonzero element of small norm can die under either specialization. -/
theorem reduceTwo_eq_zero_iff {t : ZMod p} (ht : t ^ 2 = 2) {x : OrderTwo}
    (hx : x.norm.natAbs < p) : reduceTwo ht x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hz : (↑x.norm : ZMod p) = 0 := by rw [← norm_product ht, h, zero_mul]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    exact (Zsqrtd.norm_eq_zero nonsquare_two _).mp
      (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hx))
  · rintro rfl
    exact map_zero _

variable [Fact p.Prime]

/-- There is no quadratic nonresidue of the specified norm form
inside the box of radius B. This uses an inclusive radius. -/
def NormBox (p B : ℕ) [Fact p.Prime] : Prop :=
  ∀ a b : ℤ, a.natAbs ≤ B → b.natAbs ≤ B →
    quadraticChar (ZMod p) (↑(a ^ 2 - 2 * b ^ 2 : ℤ)) ≠ -1

/-- Equality of characters on the small box. The size hypothesis on p is
used to exclude a zero on just one side. -/
theorem reduceTwo_char_eq {t : ZMod p} (ht : t ^ 2 = 2) {B : ℕ}
    (hp : B ^ 2 < p) (hB : NormBox p B) {x : OrderTwo} (hx : weight x ≤ B) :
    quadraticChar (ZMod p) (reduceTwo ht x) =
      quadraticChar (ZMod p) (reduceTwo (neg_root ht) x) := by
  by_cases hz : x = 0
  · simp [hz]
  have hn : x.norm.natAbs < p :=
    lt_of_le_of_lt ((norm_le_sq_weight x).trans (Nat.pow_le_pow_left hx _)) hp
  have h₁ := (reduceTwo_eq_zero_iff ht hn).not.mpr hz
  have h₂ := (reduceTwo_eq_zero_iff (neg_root ht) hn).not.mpr hz
  have hn' : quadraticChar (ZMod p) (↑x.norm) ≠ -1 := by
    have h := hB x.re x.im (by unfold weight at hx; omega) (by unfold weight at hx; omega)
    simpa only [Zsqrtd.norm_def, pow_two, mul_assoc] using h
  rw [← norm_product ht, map_mul] at hn'
  rcases quadraticChar_dichotomy h₁ with h | h <;>
    rcases quadraticChar_dichotomy h₂ with h' | h' <;> simp_all only [one_mul, mul_one] <;>
    contradiction

end PhaseScales

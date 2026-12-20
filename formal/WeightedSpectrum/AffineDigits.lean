import WeightedSpectrum.AffineProducts
import Mathlib.Data.Nat.ModEq

/-! Digit recovery for a homogeneous collection (r x + j)/m.
Reading the last digit modulo m works even when the digit intervals
have extensive geometric overlaps. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Finset
open scoped Classical

def step (r m n : ℕ) (p : ℕ × ℕ) : ℕ := m * p.1 + r^n * p.2

def numbers (r m D : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => (numbers r m D n ×ˢ range D).image (step r m n)

def digitLabel (r m n x : ℕ) : Label :=
  (((r : ℝ)/m)^n, (x : ℝ)/(m : ℝ)^n)

def pureMaps (r m D n : ℕ) : Finset Label :=
  (numbers r m D n).image (digitLabel r m n)

variable {r m D n : ℕ}

theorem step_injective (hm : 0 < m) (hr : Nat.Coprime r m) (hD : D ≤ m) :
    Set.InjOn (step r m n) (↑(numbers r m D n ×ˢ range D) : Set (ℕ × ℕ)) := by
  rintro ⟨x, i⟩ hx ⟨y, j⟩ hy h
  have hi : i < m := lt_of_lt_of_le (mem_range.mp (mem_product.mp hx).2) hD
  have hj : j < m := lt_of_lt_of_le (mem_range.mp (mem_product.mp hy).2) hD
  change m * x + r^n * i = m * y + r^n * j at h
  have hd : r^n * i ≡ r^n * j [MOD m] := by
    have he : m * x + r^n * i ≡ m * y + r^n * j [MOD m] := by rw [h]
    exact Nat.modEq_modulus_mul_add_iff.mp (Nat.modulus_mul_add_modEq_iff.mp he)
  have he := (Nat.ModEq.cancel_left_of_coprime (hr.pow_left n).symm hd).eq_of_lt_of_lt hi hj
  subst j
  have hx' := Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)
  exact Prod.ext hx' rfl

theorem numbers_card (hm : 0 < m) (hr : Nat.Coprime r m) (hD : D ≤ m) (n : ℕ) :
    (numbers r m D n).card = D^n := by
  induction n with
  | zero => simp [numbers]
  | succ n ih =>
    rw [numbers, card_image_iff.mpr (step_injective hm hr hD), card_product, card_range,
      ih, pow_succ]

theorem pure_card (hm : 0 < m) (hr : Nat.Coprime r m) (hD : D ≤ m) (n : ℕ) :
    (pureMaps r m D n).card = D^n := by
  refine (card_image_iff.mpr ?_).trans (numbers_card hm hr hD n)
  intro i _ j _ he
  have hp : (m : ℝ)^n ≠ 0 := by positivity
  have ht : (i : ℝ)/(m : ℝ)^n = (j : ℝ)/(m : ℝ)^n := congrArg Prod.snd he
  exact_mod_cast (div_left_inj' hp).mp ht

theorem pure_slope {g : Label} (hg : g ∈ pureMaps r m D n) :
    g.1 = ((r : ℝ)/m)^n := by
  obtain ⟨_, _, rfl⟩ := mem_image.mp hg
  rfl

end WeightedSpectrum.Affine

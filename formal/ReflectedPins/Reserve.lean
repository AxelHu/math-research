import ReflectedPins.OddPrefixes

/-! Reusing the same finite partition parameters at every larger density. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

namespace Plan

variable {d δ : ℝ} (A : Plan 1 1 d (1-d))

def reuse (h : d ≤ δ) (hd : 0 ≤ δ) : Plan 1 1 δ (1-δ) where
  δ := A.δ
  H := A.H
  J := A.J
  pos := A.pos
  small := A.small
  enough := A.enough.trans_le h
  bulk := by simp only [Nat.cast_one,le_refl]
  unit := sub_le_self _ hd
  count := A.count
  height := A.height

include A in
theorem density_pos : 0 < d := by
  have hh := A.enough
  norm_num at hh
  linarith only [hh,A.pos]

end Plan

variable {b n p K : ℕ} {d E T ε : ℝ}

theorem turn_pos (hE : 0 ≤ E) (ht : 0 ≤ T) (he : 0 ≤ ε) (n p K : ℕ) :
    0 ≤ turnCost n p K E T ε := by unfold turnCost; positivity

theorem debt_pos (A : Plan 1 1 d (1-d)) (hE : 0 ≤ E) (ht : 0 ≤ T) (he : 0 ≤ ε)
    (n p K : ℕ) : 0 ≤ debt A n p K E T ε := by
  have hh := (turn_pos hE ht he n p K).trans (A.cover n (turn_pos hE ht he n p K))
  unfold debt layerLoss
  positivity

theorem debt_mono (A : Plan 1 1 d (1-d)) (hE : 0 ≤ E) (ht : 0 ≤ T) (he : 0 ≤ ε)
    (hb : b ≤ n) (p K : ℕ) : debt A b p K E T ε ≤ debt A n p K E T ε := by
  have hn : (b:ℝ) ≤ n := Nat.cast_le.mpr hb
  have hu : turnCost b p K E T ε ≤ turnCost n p K E T ε :=
    add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hn (Nat.cast_nonneg _))) le_rfl
  have hv : A.cost b (turnCost b p K E T ε) ≤ A.cost n (turnCost n p K E T ε) :=
    add_le_add (mul_le_mul_of_nonneg_left hn A.linear_pos.le)
      (mul_le_mul_of_nonneg_left hu (by linarith only [A.constant_pos]))
  have hw : layerLoss A b p K E T ε ≤ layerLoss A n p K E T ε :=
    add_le_add (add_le_add hv (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (by linarith only [hE])) ht)) le_rfl
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hn he)) le_rfl

def reserve (A : Plan 1 1 d (1-d)) (n p K : ℕ) (E T ε : ℝ) :=
  debt A n p K E T ε+3*E+d*p*n

theorem reserve_pos (A : Plan 1 1 d (1-d)) (hE : 0 ≤ E) (ht : 0 ≤ T) (he : 0 ≤ ε)
    (n p K : ℕ) : 0 ≤ reserve A n p K E T ε := by
  have hh := debt_pos A hE ht he n p K
  have hp := A.density_pos
  unfold reserve
  positivity

end Shear

end ReflectedPins

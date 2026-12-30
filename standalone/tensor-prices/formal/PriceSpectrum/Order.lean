module

public import PriceSpectrum.Carry

/-! Comparing rotations by positive weights modulo the group order. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]

/-- Backward propagation around the circle. -/
theorem back_cycle {P : Fin a → Prop} (step : ∀ i, P (i+1) → P i)
    {i : Fin a} (base : P i) (j : Fin a) : P j := by
  have h : ∀ k : ℕ, P (i - ↑k) := by
    intro k
    induction k with
    | zero => simpa using base
    | succ k ih =>
      apply step
      rw [show (↑(k+1) : Fin a) = (↑k : Fin a) + 1 by
        change _ = _ + (↑(1:ℕ) : Fin a)
        apply Fin.ext
        simp only [Fin.val_natCast,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod],
        sub_add_eq_sub_sub,sub_add_cancel]
      exact ih
  simpa using h (i-j).val

def Same (p : ℕ) (M N : Fin a → ℕ) : Prop :=
  value p M 0 ≡ value p N 0 [MOD p^a-1]

variable {M N : Fin a → ℕ}

theorem Same.all (h : Same p M N) (hp : 1 < p) (j : Fin a) :
    value p M j ≡ value p N j [MOD p^a-1] := by
  refine back_cycle (P := fun i => value p M i ≡ value p N i [MOD p^a-1]) ?_ h j
  intro i hi
  have hm := hi.mul_left p
  rw [value_succ hp,value_succ hp] at hm
  simpa [Nat.ModEq] using hm

theorem Same.symm (h : Same p M N) : Same p N M := Nat.ModEq.symm h
theorem Same.trans {P : Fin a → ℕ} (h : Same p M N) (h' : Same p N P) : Same p M P :=
  Nat.ModEq.trans h h'

theorem split_same (hp : 1 < p) (M : Fin a → ℕ) (i : Fin a) :
    Same p (M + mark i 1) (M + mark (i-1) p) := by
  rw [Same,value_add,value_add,split_mark hp,← add_assoc]
  by_cases hi : 0 = i <;> simp [Nat.ModEq,mark,hi]

theorem step_gap {x y k : ℕ} (h : x ≡ y [MOD k]) (hlt : x < y) :
    x + k ≤ y := by
  have t := Nat.le_of_dvd (by omega : 0 < y-x) ((Nat.modEq_iff_dvd' hlt.le).mp h)
  omega

theorem normal_le (hp : 1 < p) (hn : 0 < size N)
    (h : Same p M N) (hm : ∀ i, M i < p) (j : Fin a) :
    value p M j ≤ value p N j := by
  by_contra! hc
  have := step_gap ((h.all hp j).symm) hc
  have := digit_limit p hm j
  have := value_ge hp.le N j
  omega

theorem values_determine (hp : 1 < p) (h : ∀ i, value p M i = value p N i) : M = N := by
  funext i
  have he := value_succ hp M i
  rw [h,h,value_succ hp] at he
  exact Nat.eq_of_mul_eq_mul_left (by have := power_pos hp a;omega : 0 < p^a-1)
    (Nat.add_left_cancel he.symm)

end PhasePrices.Spectrum

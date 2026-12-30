module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

/-!
# Characteristic factors and the denominator bound in the row expansion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PairedFlags

open Finset
open scoped Classical

namespace Newton

open PowerSeries

variable {R : Type*} [CommRing R]

def lin (u : R) : R⟦X⟧ := 1 - C u * X

def geo (u : R) : R⟦X⟧ := PowerSeries.mk fun n => u^n

@[simp] theorem cancel (u : R) : lin u * geo u = 1 := by
  rw [mul_comm, lin, mul_sub, mul_one, ← mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [geo]
  | succ n =>
    rw [map_sub, coeff_succ_mul_X, coeff_mul_C, geo, coeff_mk, coeff_mk,
      coeff_one, ite_eq_right (Nat.succ_ne_zero _), pow_succ, sub_self]

theorem lower (z u c l : R) (h : (z-u) * c = l) :
    geo z * C c =
      geo u * C c + (geo u * X) * (geo z * C l) := by
  have ht : geo z * C c * (lin u) = C c + X * (geo z * C l) := by
    calc
      _ = lin z * geo z * C c + X * (geo z * C l) := by
        rw [← h, map_mul, map_sub, lin, lin]
        ring
      _ = _ := by rw [cancel, one_mul]
  calc
    _ = geo z * C c * lin u * geo u := by rw [mul_assoc, cancel, mul_one]
    _ = _ := by rw [ht]; ring

variable {ι : Type*} [DecidableEq ι]

theorem vanish_prod (z : ι → R) (s : Finset ι) (n : ℕ) (hn : s.card < n) :
    coeff n (∏ i ∈ s, lin (z i)) = 0 := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty, coeff_one, ite_eq_right]
    exact Nat.ne_of_gt hn
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [prod_insert hi, mul_comm, lin, mul_sub, mul_one, ← mul_assoc, map_sub,
        coeff_succ_mul_X, coeff_mul_C, ih n (by omega), ih (n+1) (by omega)]
      simp

theorem cancel_on (z : ι → R) (s t : Finset ι) (h : t ⊆ s) :
    (∏ i ∈ s, lin (z i)) * (∏ i ∈ t, geo (z i)) =
      ∏ i ∈ s \ t, lin (z i) := by
  conv => lhs; lhs; rw [← prod_sdiff h]
  rw [mul_assoc, ← prod_mul_distrib]
  simp

end Newton

end PairedFlags

end
end CommutingLifts

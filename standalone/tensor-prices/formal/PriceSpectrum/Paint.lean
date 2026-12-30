module

public import PriceSpectrum.Branch
public import Mathlib.Algebra.BigOperators.Pi

/-! Independent colors for the coordinates of a vector alphabet. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {C : Type*}

abbrev Paint (C : Type*) (a : ℕ) := C → Marks a

def spread [Fintype C] (X : Paint C a) := ∑ c, X c

def len [Fintype C] (X : Paint C a) := size (spread X)

def Covers (p : ℕ) (X B : Paint C a) := ∀ c, Above p (X c) (B c)

section
variable [DecidableEq C]

def dye (c : C) (U : Marks a) (d : C) := if d = c then U else 0

omit [NeZero a] in
@[simp] theorem dye_self (c : C) (U : Marks a) : dye c U c = U := ite_eq_left rfl

omit [NeZero a] in
@[simp] theorem dye_other {c d : C} (h : d ≠ c) (U : Marks a) : dye c U d = 0 :=
  ite_eq_right h

omit [NeZero a] in
theorem dye_add (c : C) (U V : Marks a) :
    dye c (U+V) = dye c U + dye c V := by
  ext d i
  by_cases h : d = c <;> simp [h]

omit [NeZero a] in
theorem remove_color {c : C} {X : Paint C a} {U V : Marks a} (h : X c = U+V) :
    ∃ T, X = T + dye c V ∧ T c = U := by
  refine ⟨Function.update X c U,?_,Function.update_self ..⟩
  funext d
  by_cases he : d = c
  · simp [he,h]
  · simp [he]

variable [Fintype C]

omit [NeZero a] in
@[simp] theorem spread_dye (c : C) (U : Marks a) : spread (dye c U) = U := by
  simp [spread,dye]

omit [NeZero a] in
@[simp] theorem len_dye (c : C) (U : Marks a) : len (dye c U) = size U := by
  simp [len]

end

variable [Fintype C]

omit [NeZero a] in
@[simp] theorem spread_add (X Y : Paint C a) :
    spread (X+Y) = spread X + spread Y := by simp [spread,sum_add_distrib]

omit [NeZero a] in
@[simp] theorem len_add (X Y : Paint C a) :
    len (X+Y) = len X + len Y := by simp [len]

omit [NeZero a] in
@[simp] theorem len_zero : len (0 : Paint C a) = 0 := by simp [len,spread]

omit [NeZero a] in
theorem spread_at (X : Paint C a) (i : Fin a) :
    spread X i = ∑ c, X c i := by
  classical
  unfold spread
  induction (univ : Finset C) using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [sum_insert hc,sum_insert hc,Pi.add_apply,ih]

omit [NeZero a] in
theorem len_eq (X : Paint C a) : len X = ∑ c, size (X c) := by
  simp only [len,size,spread_at]
  rw [sum_comm]

omit [NeZero a] in
theorem zero_len {X : Paint C a} (h : len X = 0) : X = 0 := by
  rw [len_eq] at h
  exact funext fun i => eq_zero_of_size
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (mem_univ _))

theorem spread_value (X : Paint C a) (i : Fin a) :
    value p (spread X) i = ∑ c, value p (X c) i := by
  simp only [value_eq,spread_at,mul_sum]
  rw [sum_comm]

theorem Covers.nonempty {X B : Paint C a} (h : Covers p X B)
    (hx : 0 < len X) : 0 < len B := by
  by_contra! he
  have hb := zero_len (Nat.eq_zero_of_le_zero he)
  subst B
  have e : X = 0 := funext fun i => eq_zero_of_size ((h i).empty size_zero)
  simp [e] at hx

end PhasePrices.Spectrum

module

public import PriceSpectrum.Values

/-! Weights as cyclic powers and the price of one mark. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]

theorem value_eq (M : Fin a → ℕ) (i : Fin a) :
    value p M i = ∑ j, p^(j-i).val * M j := by
  unfold value weighed
  rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp (Equiv.addLeft i)
    (fun j : Fin a => p^(j-i).val * M j)]
  simp [rotate]

theorem value_next (M : Fin a → ℕ) (i : Fin a) :
    p * value p M (i+1) + M i = value p M i + p^a * M i := by
  unfold value weighed
  let f := fun j : ℕ => p^j * M (i+↑j)
  have hf := sum_range_succ f a
  rw [sum_range_succ'] at hf
  simp only [f,Fin.natCast_self,add_zero,pow_zero,one_mul] at hf
  rw [show (↑(0:ℕ) : Fin a) = 0 from rfl, add_zero] at hf
  unfold rotate
  rw [← hf, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ',mul_assoc]
  rw [add_assoc, show (↑(j+1) : Fin a) = 1+↑j by
    rw [add_comm (1:Fin a)]
    change _ = _ + (↑(1:ℕ) : Fin a)
    apply Fin.ext
    simp only [Fin.val_natCast,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]]

def mark (i : Fin a) (k : ℕ) (j : Fin a) := if j = i then k else 0

omit [NeZero a] in
theorem mark_self (i : Fin a) (k : ℕ) : mark i k i = k := ite_eq_left rfl

omit [NeZero a] in
@[simp] theorem size_mark (i : Fin a) (k : ℕ) : size (mark i k) = k := by
  simp [size,mark]

@[simp] theorem value_mark (i j : Fin a) (k : ℕ) :
    value p (mark i k) j = p^(i-j).val * k := by
  simp [value_eq,mark]

omit [NeZero a] in
@[simp] theorem size_add (M N : Fin a → ℕ) : size (M+N) = size M + size N := by
  simp [size,sum_add_distrib]

@[simp] theorem value_add (M N : Fin a → ℕ) (i : Fin a) :
    value p (M+N) i = value p M i + value p N i := by
  simp [value_eq,mul_add,sum_add_distrib]

theorem strict_upper (hp : 1 ≤ p) (a : ℕ) [NeZero a] : StrictMono (fun b => upper p a b) := by
  apply strictMono_nat_of_lt_succ
  intro d
  obtain ⟨i,h⟩ := small_rotation hp (evenMarks a d + mark 0 1)
  rw [value_add, value_mark, size_add, size_even, size_mark] at h
  have : 0 < p^(0-i).val * 1 := by have : 0 < p := hp; positivity
  have := even_value (d:=d) hp i
  omega

end PhasePrices.Spectrum

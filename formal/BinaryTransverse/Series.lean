import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The coefficient in degree q is evaluated before any cancellation.
For q > 32 the exponent 32 - q is negative. -/
open Finset
namespace BinaryTransverse

def binomial (n : ℤ) (i : ℕ) : ℤ :=
  if n < 0 then (-1 : ℤ) ^ i * ((-n).toNat + i - 1).choose i
  else n.toNat.choose i

def layer (q : ℕ) : ℤ :=
  ∑ i ∈ range (q+1), (2 : ℤ)^i * (Nat.choose 45 i : ℤ) *
    binomial (32 - (q : ℤ)) (q - i)

private def terms (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => terms f n + f n

private theorem terms_eq (f : ℕ → ℤ) (n : ℕ) :
    terms f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [terms]
  | succ n ih => rw [terms, ih, sum_range_succ]

private def chooseFast (n i : ℕ) : ℤ :=
  (↑(n.descFactorial i / i.factorial) : ℤ)

private def signedFast (n : ℤ) (i : ℕ) : ℤ :=
  if n < 0 then (-1 : ℤ)^i * chooseFast ((-n).toNat + i - 1) i
  else chooseFast n.toNat i

private def fast (q : ℕ) : ℤ :=
  terms (fun i => (2 : ℤ)^i * chooseFast 45 i *
    signedFast (32 - (q : ℤ)) (q - i)) (q+1)

private theorem fast_eq (q : ℕ) : fast q = layer q := by
  simp only [fast, layer, binomial, terms_eq, signedFast, chooseFast,
    Nat.choose_eq_descFactorial_div_factorial]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem first_forty : (∑ q ∈ range 40, layer q) = 18790235519409189638233 := by
  have h : terms fast 40 = 18790235519409189638233 := by decide +kernel
  simpa only [terms_eq, fast_eq] using h

set_option maxRecDepth 4096 in
theorem last_known : layer 39 = Nat.choose 45 6 := by
  rw [← fast_eq, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem length_from_layers (H : ℕ → ℕ) (known : ∀ q < 40, (H q : ℤ) = layer q)
    (last : H 40 = 1) : (∑ q ∈ range 41, H q) = 18790235519409189638234 := by
  have h : ((∑ q ∈ range 40, H q : ℕ) : ℤ) = 18790235519409189638233 := by
    rw [Nat.cast_sum, ← first_forty]
    exact sum_congr rfl (fun q hq => known q (mem_range.mp hq))
  rw [sum_range_succ, last]
  omega

end BinaryTransverse

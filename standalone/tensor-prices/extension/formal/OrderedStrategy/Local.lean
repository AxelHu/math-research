module

public import OrderedStrategy.Phase

@[expose] public section

/-!
# A p-dimensional monomial observable

At each input the permutation is translation by the high digit. Its phase
uses the polarized carry kernel. Subtracting the orbit sum in the larger
phase group ensures that the p-th power is exactly the identity.
-/

namespace OrderedPhases.Strategy

open Finset OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime]

/-- The local contribution to the split carry. -/
def piece (a f h t : ZMod p) : ZMod p := -(f * kernel a h t)

/-- The sum over one orbit is independent of its starting point. -/
def offset (a f h : ZMod p) : ZMod p := ∑ q : ZMod p, piece a f h (q*h)

theorem sum_field (φ : ZMod p → ZMod (p^2)) :
    (∑ q ∈ range p, φ q) = ∑ q : ZMod p, φ q := by
  refine sum_bij' (fun q _ => (q : ZMod p)) (fun x _ => x.val)
    (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr x.val_lt) ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    exact ZMod.val_natCast_of_lt (mem_range.mp hq)
  · exact fun x _ => ZMod.natCast_zmod_val x

theorem offset_eq (a f h t : ZMod p) :
    (∑ q : ZMod p, piece a f h (t+q*h)) = offset a f h := by
  by_cases hh : h = 0
  · simp [hh, offset, ZMod.card, nsmul_eq_mul]
  refine Fintype.sum_equiv (Equiv.addLeft (t/h)) _ _ ?_
  intro q
  change piece a f h (t+q*h) = piece a f h ((t/h+q)*h)
  rw [add_mul, div_mul_cancel₀ _ hh]

/-- One-site phase increment, in units of 1/p² of a turn. -/
def step (a f h t : ZMod p) : ZMod (p ^ 2) :=
  scale p (piece a f h t) - phase (offset a f h)

theorem step_sum (a f h t : ZMod p) :
    (∑ q ∈ range p, step a f h (t+q*h)) = 0 := by
  rw [sum_field (fun q => step a f h (t+q*h))]
  simp only [step, sum_sub_distrib, sum_const, card_univ, ZMod.card]
  rw [← map_sum, offset_eq, scale_eq, sub_self]

/-- A monomial operation represented by its action on a basis label and
the exponent of its coefficient. -/
def translate (h : ZMod p) (δ : ZMod p → ZMod (p^2)) :
    Equiv.Perm (ZMod p × ZMod (p^2)) where
  toFun x := (x.1 + h, x.2 + δ x.1)
  invFun y := (y.1 - h, y.2 - δ (y.1 - h))
  left_inv x := by simp
  right_inv y := by simp

theorem translate_pow_apply (h : ZMod p) (δ : ZMod p → ZMod (p^2))
    (n : ℕ) (t : ZMod p) (e : ZMod (p^2)) :
    (translate h δ ^ n) (t,e) = (t + n*h, e + ∑ q ∈ range n, δ (t+q*h)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (translate h δ), Equiv.Perm.mul_apply, ih, sum_range_succ, Nat.cast_succ]
    change (t+n*h+h, (e+_)+_) = _
    rw [add_mul, one_mul, add_assoc, add_assoc]

theorem translate_pow_prime (h : ZMod p) (δ : ZMod p → ZMod (p^2))
    (hδ : ∀ t, ∑ q ∈ range p, δ (t+q*h) = 0) : translate h δ ^ p = 1 := by
  apply Equiv.ext
  rintro ⟨t,e⟩
  rw [translate_pow_apply, hδ, CharP.cast_eq_zero]
  simp

def localOp (a f h : ZMod p) : Equiv.Perm (ZMod p × ZMod (p^2)) :=
  translate h (step a f h)

theorem localOp_pow_prime (a f h : ZMod p) : localOp a f h ^ p = 1 :=
  translate_pow_prime _ _ (step_sum a f h)

end OrderedPhases.Strategy

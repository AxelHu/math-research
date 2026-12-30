module
public import Mathlib.Algebra.Order.Rearrangement
public import CommutingLifts.RectanglesConvex

/-!
# The strict Weyl alternant bound for an extremal table column
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Rectangles

open Finset

variable {r : ℕ}

def saving (σ : Equiv.Perm (Fin r)) (f g : Fin r → ℤ) : ℤ :=
  (∑ i, f i * g i) - ∑ i, f i * g (σ i)

theorem saving_nonneg (σ : Equiv.Perm (Fin r)) {f g : Fin r → ℤ}
    (hf : Antitone f) (hg : Antitone g) : 0 ≤ saving σ f g :=
  sub_nonneg.mpr (hf.monovary hg).sum_mul_comp_perm_le_sum_mul

theorem gap_square (σ : Equiv.Perm (Fin r)) (f g : Fin r → ℤ) :
    (∑ i, (f i - g (σ i)) ^ 2) =
    (∑ i, (f i - g i) ^ 2) + 2 * saving σ f g := by
  have eq := Equiv.sum_comp σ (fun i => g i ^ 2)
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, saving]
  rw [eq]
  ring

theorem strict_diagonal {σ : Equiv.Perm (Fin r)} (hne : σ ≠ 1)
    {ρ : Fin r → ℤ} (h : Function.Injective ρ) : 0 < saving σ ρ ρ := by
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra! hσ
    exact hne (Equiv.ext hσ)
  have hd : ρ i - ρ (σ i) ≠ 0 := sub_ne_zero.mpr (h.ne (Ne.symm hi))
  have pos : 0 < ∑ k, (ρ k - ρ (σ k)) ^ 2 :=
    Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hd⟩
  rw [gap_square] at pos
  simpa using pos

theorem saving_add (σ : Equiv.Perm (Fin r)) (f g ρ : Fin r → ℤ) :
    saving σ (f + ρ) (g + ρ) =
    saving σ f g + saving σ f ρ + saving σ ρ g + saving σ ρ ρ := by
  simp only [saving, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- All nonidentity alternant terms are outside the squared norm of the column. -/
theorem extremal_strict {σ : Equiv.Perm (Fin r)} (hne : σ ≠ 1)
    {α γ ρ : Fin r → ℤ} (ha : Antitone α) (hc : Antitone γ) (hr : StrictAnti ρ) :
    (∑ i, (γ i - α i) ^ 2) <
      ∑ i, (γ i + ρ i - (α (σ i) + ρ (σ i))) ^ 2 := by
  change _ < ∑ i, ((γ + ρ) i - (α + ρ) (σ i)) ^ 2
  have pos := strict_diagonal hne hr.injective
  rw [gap_square, saving_add]
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  have := saving_nonneg σ hc ha
  have := saving_nonneg σ hc hr.antitone
  have := saving_nonneg σ hr.antitone ha
  omega

end Rectangles

end
end CommutingLifts

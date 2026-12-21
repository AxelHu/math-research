import CriticalPartners.AnalyticWindow
import CriticalPartners.Cells
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The bit indices in a moving window. This realizes the product law
whose mean information occurs in the analytic sign computation. -/

noncomputable section

namespace CriticalPartners

open Finset Real

abbrev BitIndices (w : ℕ → ℝ) (j n : ℕ) :=
  Σ i : ↥(Ico j n), Fin (free w i.val)

def array (w p : ℕ → ℝ) (j n : ℕ) : BitIndices w j n → ℝ :=
  fun i => p i.fst.val

theorem array_mean (w p : ℕ → ℝ) (j n : ℕ) :
    meanBits (array w p j n) = window w (weight p) j n := by
  unfold meanBits
  rw [Fintype.sum_sigma]
  simp only [array, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sum_coe_sort (Ico j n) (fun i => (free w i : ℝ) * bits (p i))

theorem array_count {w : ℕ → ℝ} {D : ℕ} (h₀ : ∀ i, 0 ≤ w i) (h₁ : ∀ i, w i ≤ D)
    (j n : ℕ) : Fintype.card (BitIndices w j n) ≤ n * D := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [sum_coe_sort (Ico j n) (free w)]
  apply (sum_le_sum (s := Ico j n) (fun i _ => free_le h₀ h₁ i)).trans
  rw [sum_const, Nat.card_Ico, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.sub_le n j)

theorem array_range (w ρ : ℕ → ℝ) (q : ℝ → ℝ) (j n : ℕ)
    (i : BitIndices w j n) : FairRange (array w (probability q ρ) j n i) :=
  probability_domain q ρ _

/-- Probability after a prefix times the conditional product. -/
theorem sigma_mass {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι ⊕ κ → ℝ) (x : ι ⊕ κ → Bool) :
    mass p x = mass (fun i => p (Sum.inl i)) (fun i => x (Sum.inl i)) *
      mass (fun i => p (Sum.inr i)) (fun i => x (Sum.inr i)) := by
  unfold mass
  rw [Fintype.prod_sum_type]

/-- Conditional information is exactly the log mass ratio. -/
theorem log_mass_ratio {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι ⊕ κ → ℝ)
    (hp : ∀ i, FairRange (p i)) (x : ι ⊕ κ → Bool) :
    -log (mass p x / mass (fun i => p (Sum.inl i)) (fun i => x (Sum.inl i))) / log 2 =
    information (fun i => p (Sum.inr i)) (fun i => x (Sum.inr i)) := by
  have h₀ := mass_pos (fun i : ι => hp (Sum.inl i)) (fun i => x (Sum.inl i))
  rw [sigma_mass, mul_div_cancel_left₀ _ h₀.ne']
  rfl

end CriticalPartners

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Weak square bounds for arrays of Fourier coefficients

The threshold variable is the squared modulus. This avoids square roots
in the product-layer and small-tail estimates.
-/

namespace FourierEnvelopes

noncomputable section
open Finset
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B]

def count (a : A → ℂ) (t : ℝ) : ℝ := (#{i | t < ‖a i‖^2} : ℝ)

def Weak (a : A → ℂ) (K : ℝ) : Prop := ∀ t : ℝ, 0 < t → t * count a t ≤ K

theorem count_nonneg (a : A → ℂ) (t : ℝ) : 0 ≤ count a t := Nat.cast_nonneg _

theorem count_sum (a : A → ℂ) (t : ℝ) :
    count a t = ∑ i, if t < ‖a i‖^2 then (1 : ℝ) else 0 := by
  rw [← sum_filter]
  simp [count]

theorem count_pull {a : A → ℂ} {b : B → ℂ}
    (f : A → B) (hf : Function.Injective f) (h : ∀ i, a i = b (f i))
    (t : ℝ) : count a t ≤ count b t := by
  unfold count
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn f _ hf.injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, by rw [← h]; exact (mem_filter.mp hi).2⟩

theorem Weak.pull {a : A → ℂ} {b : B → ℂ} {K : ℝ} (hb : Weak b K)
    (f : A → B) (hf : Function.Injective f) (h : ∀ i, a i = b (f i)) : Weak a K :=
  fun t ht => (mul_le_mul_of_nonneg_left (count_pull f hf h t) ht.le).trans (hb t ht)

variable {K : ℝ} {b : B → ℂ}

theorem Weak.mul (hb : Weak b K) (z : ℂ) (t : ℝ) (ht : 0 < t) :
    t * count (fun j => z * b j) t ≤ K * ‖z‖^2 := by
  by_cases hz : z = 0
  · simp [count, hz, ht.not_gt]
  have hz' : 0 < ‖z‖^2 := pow_pos (norm_pos_iff.mpr hz) _
  have he : count (fun j => z * b j) t = count b (t / ‖z‖^2) := by
    simp only [count, norm_mul, mul_pow, div_lt_iff₀ hz']
    simp_rw [mul_comm (‖z‖^2)]
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hb _ (div_pos ht hz')) hz'.le)
  exact le_of_eq (by field_simp)

theorem Weak.products (hb : Weak b K) (a : A → ℂ) :
    Weak (fun p : A × B => a p.1 * b p.2) (K * ∑ i, ‖a i‖^2) := by
  intro t ht
  rw [count_sum, Fintype.sum_prod_type, mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  simpa only [count_sum] using hb.mul (a i) t ht

theorem product_energy (a : A → ℂ) (b : B → ℂ) :
    (∑ p : A × B, ‖a p.1 * b p.2‖^2) = (∑ i, ‖a i‖^2) * ∑ j, ‖b j‖^2 := by
  rw [Fintype.sum_prod_type, sum_mul]
  simp_rw [norm_mul, mul_pow, mul_sum]

end
end FourierEnvelopes

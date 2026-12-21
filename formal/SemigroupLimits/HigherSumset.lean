import SemigroupLimits.FourRows
import SemigroupLimits.FourthCover
import SemigroupLimits.FiniteSupport

/-!
# Higher signed sumsets have a uniform fourth-moment bound

Given a finite dictionary of primitive ratios at length 4n, the constant
does not depend on the size or height of the polynomial's spectrum.
-/

namespace SemigroupLimits

noncomputable section
open Finset FourRows

variable {S : Set ℤ} {n : ℕ} {R : Finset ℚ}

def fourthConstant (n : ℕ) (R : Finset ℚ) : ℝ := ((4*n*R.card : ℕ) : ℝ)^(4*n) + 1

theorem fourthConstant_pos (n : ℕ) (R : Finset ℚ) : 0 < fourthConstant n R := by
  unfold fourthConstant
  positivity

theorem Ratios.poly_bound {B : Type*} [Fintype B] (hR : Ratios (4*n) S R)
    (h0 : 0 ∈ S) (hS : ∀ x ∈ S, -x ∈ S) {k : B → ℤ}
    (hk : Function.Injective k) (hm : ∀ i, k i ∈ Sumset n S) (v : B → ℂ) :
    fourth (poly k v) ≤ fourthConstant n R * (energy (poly k v))^2 := by
  choose word hx hs hr using (fun b => reduced_word h0 (hm b))
  have hcover := covers_from_ratios hR available (separate hk hs)
    (entry_mem hS hx) (reduced hr) (quartet_sum hs)
  let d : ↥(alphabet (entry word)) := ⟨0, mem_insert_self _ _⟩
  apply (hcover.fourth_bound d hk v).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hc := arrow_count (owner (n := n)) R
  have hc' : (Fintype.card (Arrow (owner (n := n)) R) : ℝ)
      ≤ ((4*n*R.card : ℕ) : ℝ)^(4*n) := by exact_mod_cast hc
  exact hc'.trans (le_add_of_nonneg_right zero_le_one)

theorem Ratios.fourth_bound {P : Wave} (hR : Ratios (4*n) S R)
    (h0 : 0 ∈ S) (hS : ∀ x ∈ S, -x ∈ S) (hP : Modes (Sumset n S) P) :
    fourth P ≤ fourthConstant n R * (energy P)^2 := by
  obtain ⟨s, hs, he⟩ := hP.as_poly
  have h := hR.poly_bound h0 hS (k := fun b : ↥s => b.val) Subtype.val_injective
    (fun b => hs _ b.property) (fun b => fourierCoeff P b.val)
  rwa [← he] at h

end
end SemigroupLimits

import SemigroupLimits.AnalyticPart

/-!
# Frequency expansions with arbitrary finite labels
-/

namespace SemigroupLimits

noncomputable section
open Finset
open scoped ComplexConjugate

variable {B : Type*} [Fintype B]

def term (k : ℤ) (v : ℂ) : Wave := v • (fourier k : Wave)
def poly (k : B → ℤ) (v : B → ℂ) : Wave := ∑ i, term (k i) (v i)

theorem avg_sum (f : B → Wave) : avg (∑ i, f i) = ∑ i, avg (f i) :=
  map_sum avgCLM _ _

theorem term_mul (k l : ℤ) (u v : ℂ) :
    term k u * term l v = term (k+l) (u*v) := by
  rw [term, term, term, smul_mul_assoc, mul_smul_comm, fourier_mul, smul_smul]

theorem term_orthogonal (k l : ℤ) (u v : ℂ) :
    avg (term k u * star (term l v)) = if k = l then u * conj v else 0 := by
  rw [term, term, star_smul, star_fourier, Complex.star_def]
  change avg (term k u * term (-l) (conj v)) = _
  rw [term_mul, term, avg_smul, avg_fourier, ← sub_eq_add_neg]
  by_cases h : k = l <;> simp [sub_eq_zero, h]

theorem poly_modes {S : Set ℤ} {k : B → ℤ} (hk : ∀ i, k i ∈ S) (v : B → ℂ) :
    Modes S (poly k v) := by
  classical
  unfold poly
  induction (univ : Finset B) using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (.mode (hk i) _) ih

theorem mean_energy (f : Wave) : avg (f * star f) = (energy f : ℂ) :=
  normSq_mean f

theorem poly_energy {k : B → ℤ} (hk : Function.Injective k) (v : B → ℂ) :
    energy (poly k v) = ∑ i, ‖v i‖^2 := by
  classical
  apply Complex.ofReal_injective
  rw [← mean_energy, poly, star_sum, sum_mul, avg_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, avg_sum, sum_eq_single_of_mem i (mem_univ _)]
  · rw [term_orthogonal, if_pos rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro j _ hji
    rw [term_orthogonal, if_neg (fun h => hji (hk h).symm)]

theorem poly_square (k : B → ℤ) (v : B → ℂ) :
    poly k v * poly k v = ∑ i, ∑ j, term (k i + k j) (v i * v j) := by
  rw [poly, sum_mul]
  simp_rw [mul_sum, term_mul]

theorem fourth_eq (F : Wave) :
    fourth F = ‖avg (F * F * star (F * F))‖ := by
  rw [mean_energy, Complex.norm_of_nonneg (energy_nonneg _), energy, fourth]
  simp_rw [ContinuousMap.mul_apply, norm_mul, ← sq, ← pow_mul]

theorem poly_fourth_expansion (k : B → ℤ) (v : B → ℂ) :
    fourth (poly k v) =
      ‖∑ i, ∑ j, ∑ a, ∑ b,
        if k i + k j = k a + k b then (v i * v j) * conj (v a * v b) else 0‖ := by
  rw [fourth_eq, poly_square]
  simp_rw [star_sum, sum_mul, mul_sum, avg_sum, term_orthogonal]

end
end SemigroupLimits

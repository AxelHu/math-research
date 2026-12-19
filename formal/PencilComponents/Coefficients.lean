import PencilComponents.Binary
import PencilComponents.Quotient

/-! The actual coefficient ideal and the seven normalized equations
generate the same ideal as soon as 2 is a unit. -/
noncomputable section
namespace PencilComponents.Cubic
open MvPolynomial

variable (K : Type*) [CommRing K]

def coefficients (i : Fin 7) : Polys K :=
  (polynomial (X : Fin 4 → Polys K) ^ 2).coeff i.val

def coefficientIdeal : Ideal (Polys K) :=
  Ideal.span (Set.range (coefficients K))

theorem coefficientIdeal_eq (h2 : IsUnit (2 : K)) :
    coefficientIdeal K = ideal K := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [coefficients, actual_coeff]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have htwo : IsUnit (2 : Polys K) := by
      simpa [map_ofNat] using h2.map (algebraMap K (Polys K))
    have hu : IsUnit (factor (Polys K) i) := by
      fin_cases i <;> simp [factor, htwo]
    have mem : coefficients K i ∈ coefficientIdeal K :=
      Ideal.subset_span (Set.mem_range_self i)
    rw [coefficients, actual_coeff] at mem
    obtain ⟨r, hr⟩ := hu.exists_left_inv
    have h := Ideal.mul_mem_left _ r mem
    rwa [← mul_assoc, hr, one_mul] at h

theorem square_length (F : Type*) [Field F] [NeZero (2 : F)] :
    Module.finrank F (Polys F ⧸ coefficientIdeal F) = 8 := by
  rw [coefficientIdeal_eq F (isUnit_iff_ne_zero.mpr (NeZero.ne _))]
  exact length_eight F

end PencilComponents.Cubic

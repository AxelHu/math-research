import ProjectiveMultipliers.FourTraces
import ProjectiveMultipliers.Graded

/-! A nonreal trace square inside the length-zero kernel, with a
uniform bound of four on the exponent of the commutator. -/

noncomputable section

namespace ProjectiveMultipliers

open Matrix
open scoped ComplexConjugate

variable {G : Type*} [Group G] {L : Layers G}

/-- The group obtained by forgetting the length labels on the signed words. -/
def underlying (L : Layers G) : Subgroup G where
  carrier := {g | ∃ d e, Signed L g d e}
  one_mem' := ⟨0,0,Signed.one⟩
  mul_mem' := by
    rintro _ _ ⟨d,e,hd⟩ ⟨i,j,hi⟩
    exact ⟨d+i,e+j,Signed.mul hd hi⟩
  inv_mem' := by
    rintro _ ⟨d,e,hd⟩
    exact ⟨e,d,Signed.inv hd⟩

theorem comm_balanced {X Y : G} (hx : X ∈ underlying L) (hy : Y ∈ underlying L) :
    X*Y*X⁻¹*Y⁻¹ ∈ balanced L := by
  obtain ⟨d,e,hd⟩ := hx
  obtain ⟨i,j,hi⟩ := hy
  have h := (((hd.mul hi).mul hd.inv).mul hi.inv)
  rw [show e+j+d+i = d+i+e+j by omega] at h
  exact ⟨_,h⟩

private theorem comm_trace {H : Subgroup Lift} (D : Data H) (j : ℕ) :
    (mat (D.Z^j*D.W*(D.Z^j)⁻¹*D.W⁻¹)).trace =
      2*(mat D.W 0 0 * mat D.W 1 1) -
        (mat D.W 0 1 * mat D.W 1 0) * ((D.z^2)^j+((D.z^2)⁻¹)^j) := by
  have hz : D.z ≠ 0 := by
    intro h
    have hh := D.large
    rw [h, norm_zero] at hh
    exact (not_lt_of_ge zero_le_one) hh
  have hpow : D.z^j*D.z⁻¹^j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
  have hdiag : (↑D.Z : Mat) = diagonal ![D.z,D.z⁻¹] := D.diag
  rw [← inv_pow D.z 2, pow_right_comm D.z 2 j, pow_right_comm D.z⁻¹ 2 j]
  simp only [mat, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    SpecialLinearGroup.coe_pow, hdiag, Matrix.diagonal_pow, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    cons_val_zero, cons_val_one, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.diagonal_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide), Pi.pow_apply]
  linear_combination 2 * mat D.W 0 0 * mat D.W 1 1 * hpow

/-- One of the first four commutators has nonreal trace square.
It lies in the length-zero subgroup, even with unequal spellings. -/
theorem four_commutators (L : Layers Lift) (D : Data (underlying L)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧
      D.Z^j*D.W*(D.Z^j)⁻¹*D.W⁻¹ ∈ balanced L ∧
      traceSq (D.Z^j*D.W*(D.Z^j)⁻¹*D.W⁻¹) ≠
        conj (traceSq (D.Z^j*D.W*(D.Z^j)⁻¹*D.W⁻¹)) := by
  have hdet : mat D.W 0 0 * mat D.W 1 1 - mat D.W 0 1 * mat D.W 1 0 = 1 :=
    (Matrix.det_fin_two (mat D.W)).symm.trans (SpecialLinearGroup.det_coe D.W)
  have hu : 1 < ‖D.z^2‖ := by
    rw [norm_pow]
    exact one_lt_pow₀ D.large (by decide)
  obtain ⟨j,hj,hj',h⟩ := four_traces hu D.twist
    (mul_ne_zero two_ne_zero (mul_ne_zero (D.full 0 0) (D.full 1 1)))
    (mul_ne_zero (D.full 0 1) (D.full 1 0)) (by linear_combination 2*hdet)
  refine ⟨j,hj,hj',comm_balanced ((underlying L).pow_mem D.hZ _) D.hW,?_⟩
  rw [traceSq, comm_trace D]
  exact h

end ProjectiveMultipliers

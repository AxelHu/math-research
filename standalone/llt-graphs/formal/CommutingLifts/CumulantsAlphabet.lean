module
public import CommutingLifts.CumulantsCumulantShift
public import CommutingLifts.CumulantsMacdonaldCumulant

/-!
# Vandermonde specialization at one more zero variable and Schur stability
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Finset MvPolynomial
open scoped Classical
variable {n : ℕ} {R : Type*} [CommRing R]

/-- Add a final zero part, without changing the order of the previous ones. -/
def pad (a : Fin n → ℕ) : Fin (n+1) → ℕ := Fin.snoc a 0

abbrev dropLast (R : Type*) [CommRing R] (n : ℕ) :=
  killCompl (R := R) (Fin.castSucc_injective n)

theorem last_missing : Fin.last n ∉ Set.range (@Fin.castSucc n) :=
  fun ⟨i,hi⟩ => (Fin.castSucc_lt_last i).ne hi

theorem dropLast_last : dropLast R n (X (Fin.last n)) = 0 := by
  exact killCompl_monomial_eq_zero_of_notMem_range _ _
    (Finsupp.mem_support_iff.mpr (by simp : Finsupp.single (Fin.last n) 1 (Fin.last n) ≠ 0))
    last_missing

theorem dropLast_X (i : Fin n) : dropLast R n (X i.castSucc) = X i := by
  rw [← rename_X Fin.castSucc i]
  exact killCompl_rename_app _ _

theorem drop_delta (n : ℕ) :
    dropLast R n (vandermonde R (n+1)) =
      monomial (expVec (fun _ : Fin n => 1)) 1 * vandermonde R n := by
  let A (m : ℕ) := Matrix.of fun i j : Fin m => (X j : MvPolynomial (Fin m) R)^deltaVec i
  let B := (dropLast R n).mapMatrix (A (n+1))
  have hb (i j) : B i j = (dropLast R n (X j)) ^ deltaVec i :=
    map_pow (dropLast R n) _ _
  have hm : B.submatrix Fin.castSucc Fin.castSucc =
      Matrix.of fun i j : Fin n => X j * A n i j := by
    apply Matrix.ext
    intro i j
    rw [Matrix.submatrix_apply,hb,dropLast_X,Matrix.of_apply,
      show deltaVec i.castSucc = deltaVec i + 1 by unfold deltaVec; simp; omega,pow_succ']
    rfl
  have hp : (∏ i : Fin n, (X i : MvPolynomial (Fin n) R)) =
      monomial (expVec (fun _ : Fin n => 1)) 1 := by
    simpa only [pow_one] using prod_powers (R := R) (fun _ : Fin n => 1)
  change dropLast R n (A (n+1)).det = _ * (A n).det
  rw [AlgHom.map_det,Matrix.det_succ_column B (Fin.last n),
    sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
  · rw [hb,show deltaVec (Fin.last n) = 0 by simp [deltaVec],pow_zero,Fin.succAbove_last,
      hm,Matrix.det_mul_row,hp,pow_add,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul,one_mul]
  · intro i _ hi
    have hz : deltaVec i ≠ 0 := by
      have hl := lt_of_le_of_ne (Fin.le_last i) hi
      unfold deltaVec
      omega
    rw [hb,dropLast_last,zero_pow hz,mul_zero,zero_mul]

theorem pad_shift (a : Fin n → ℕ) :
    (expVec (fun _ : Fin n => 1) + shifted a).mapDomain Fin.castSucc = shifted (pad a) := by
  apply Finsupp.ext
  intro i
  cases i using Fin.lastCases with
  | last => rw [Finsupp.mapDomain_of_notMem_range _ _ last_missing]; simp [shifted,pad,deltaVec]
  | cast j =>
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
    simp [shifted,pad,deltaVec]
    omega

/-- Compatibility of bialternant coefficient extraction with changing
alphabet size. This includes n = 0 and requires no symmetry. -/
theorem schur_stable (a : Fin n → ℕ) (f : MvPolynomial (Fin (n+1)) R) :
    schurCoeff a (dropLast R n f) = schurCoeff (pad a) f := by
  rw [schurCoeff,schurCoeff,← pad_shift,← coeff_killCompl (Fin.castSucc_injective n)]
  rw [map_mul,show killCompl (R := R) (Fin.castSucc_injective n)
      (vandermonde R (n+1)) = _ from drop_delta n,mul_assoc,coeff_monomial_mul,one_mul]

end Alternant

end Cumulants

end
end CommutingLifts

module
public import CommutingLifts.CumulantsAlternantDivision

/-!
# Universal integral Schur polynomials and literal basis expansion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Finset MvPolynomial
open scoped Classical
variable {n : ℕ} {R : Type*} [CommRing R]

/-- The integral bialternant quotient, transported over the integers. -/
def schurPoly (R : Type*) [CommRing R] (a : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  MvPolynomial.map (Int.castRingHom R) (delta_divides a).choose

theorem alternant_map {S : Type*} [CommRing S] (f : R →+* S) (b : Fin n → ℕ) :
    MvPolynomial.map f (alternant R b) = alternant S b := by
  rw [alternant,alternant,RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change MvPolynomial.map f ((X j)^b i) = (X j)^b i
  rw [map_pow,map_X]

theorem delta_schur (a : Fin n → ℕ) :
    vandermonde R n * schurPoly R a = minor R a := by
  have hd : minor ℤ a = vandermonde ℤ n * (delta_divides a).choose := (delta_divides a).choose_spec
  have he := congrArg (MvPolynomial.map (Int.castRingHom R)) hd
  unfold minor vandermonde at he
  rw [map_mul,alternant_map,alternant_map] at he
  exact he.symm

theorem delta_ne [Nontrivial R] (n : ℕ) : vandermonde R n ≠ 0 := by
  have h : Antitone (fun _ : Fin n => (0 : ℕ)) := antitone_const
  have e := dual (R := R) h h
  rw [ite_eq_left rfl,minor,show ⇑(shifted (fun _ : Fin n => 0)) = deltaVec by
    funext i; simp [shifted]] at e
  intro hz
  rw [vandermonde] at hz
  simp [hz] at e

theorem delta_permute (b : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    rename σ (alternant R b) = (↑(Equiv.Perm.sign σ) : ℤ) * alternant R b := by
  let M := Matrix.of fun k l => (X l : MvPolynomial (Fin n) R) ^ b k
  let f := rename σ (R := R)
  have he : f.mapMatrix M = M.submatrix id σ := by
    apply Matrix.ext
    intro k l
    change f (X l ^ b k) = X (σ l) ^ b k
    rw [map_pow,rename_X]
  change f M.det = _ * M.det
  rw [AlgHom.map_det,he,Matrix.det_permute']

theorem schur_symmetric [IsDomain R] (a : Fin n → ℕ) : Symmetric (schurPoly R a) := by
  intro σ
  have hn : rename σ (vandermonde R n) ≠ 0 := by
    intro h
    exact delta_ne n ((rename_injective _ σ.injective) (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ hn
  rw [← map_mul,delta_schur,minor,delta_permute,vandermonde,delta_permute,mul_assoc]
  exact congrArg (_ * ·) (delta_schur a).symm

theorem unit_schur {a b : Fin n → ℕ} (ha : Antitone a) (hb : Antitone b) :
    schurCoeff a (schurPoly R b) = if b = a then 1 else 0 := by
  rw [schurCoeff,delta_schur,dual ha hb]

theorem schur_expansion [IsDomain R] [CharZero R]
    {F : MvPolynomial (Fin n) R} (hf : Symmetric F) :
    F = ∑ b ∈ shapes (vandermonde R n * F), C (schurCoeff b F) * schurPoly R b := by
  apply mul_left_cancel₀ (delta_ne n)
  conv_lhs => rw [reconstruct hf]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun b _ => by rw [mul_left_comm (vandermonde R n),delta_schur]

end Alternant

end Cumulants

end
end CommutingLifts

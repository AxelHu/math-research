module
public import CommutingLifts.CumulantsModified

/-!
# The Macdonald theorem as a bivariate polynomial identity with a determinant coefficient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Finset ColorTable Restrictions Stock
open scoped Classical
variable {T L : Type*} {h : T → ℕ} [LinearOrder L]

open Blocks Alternant Polynomial
variable [LinearOrder T] {p : T → Prop} {n s : ℕ}

variable [Fintype T] (c : T → Clr s) (π : Part s)
attribute [local instance] ChainWeight.partType

def full (w : Box h → Fin n) : QT :=
  ∑ ρ : Part s, Series.mu ρ • weight c ρ w

theorem full_coeff (k : ℕ) (u : Box h → Fin n) :
    (collect (full c) u).coeff k = macdonald c u k := by
  change (Polynomial.lcoeff ℤ[X] k).toAddMonoidHom (collect (full c) u) = _
  rw [map_collect]
  unfold collect full macdonald hhl
  simp only [map_sum,map_zsmul]
  rw [sum_comm]
  apply sum_congr rfl
  intro ρ _
  rw [smul_sum]
  refine sum_congr (univ_eq _ _) fun x _ => ?_
  let w := (inventory u).read x
  change Series.mu ρ • (mon (score c ρ w (desc w)) (major (desc w))).coeff k =
    _
  rw [mon,coeff_C_mul_X_pow]
  by_cases he : major (desc w) = k
  · rw [ite_eq_left he.symm,ite_eq_left he]
  · rw [ite_eq_right (Ne.symm he),ite_eq_right he]

theorem numerator_coeff (h : T → ℕ) (a : Fin n → ℕ) (k : ℕ) :
    (schurCoeff a (numerator c h n)).coeff k =
      Alternant.extract a (fun u : Box h → Fin n => macdonald c u k) := by
  rw [numerator_eq,coefficient]
  refine (map_extract a (collect (full (n := n) (h := h) c))
    (Polynomial.lcoeff ℤ[X] k).toAddMonoidHom).trans ?_
  exact congrArg (Alternant.extract a) (funext (full_coeff c k))

def liftQT (Q : Polynomial ℕ[X]) : QT :=
  Q.map (Polynomial.mapRingHom (Nat.castRingHom ℤ))

/-- Modified Macdonald positivity, with the HHL filling definition.
The two sides are polynomial identities, with the original determinant,
the original factorial weights and independent products over blocks. -/
theorem macdonald_product (h : T → ℕ) {a : Fin n → ℕ} (ha : Antitone a) :
    ∃ Q : Polynomial ℕ[X],
      C ((X-1)^s : ℤ[X]) * liftQT Q = schurCoeff a (numerator c h n) := by
  obtain ⟨Q,hQ⟩ := macdonald_schur c h ha
  refine ⟨Q,AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)⟩
  rw [coeff_C_mul,liftQT,coeff_map,numerator_coeff]
  exact hQ k

end Ribbon

end Cumulants

end
end CommutingLifts

import RotatingProducts.GuardTaylor.Vanishing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! Translation and the total degree obstruction for formal series. -/

noncomputable section

namespace GuardTaylor

open Finset MvPolynomial

variable {σ K : Type*} [Field K]

/-- Substitute X + ξ in a polynomial. -/
def translate (ξ : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => X i + C (ξ i)

theorem translate_inverse (ξ : σ → K) (p : MvPolynomial σ K) :
    translate (-ξ) (translate ξ p) = p := by
  have he : (translate (-ξ)).comp (translate ξ) = AlgHom.id K (MvPolynomial σ K) := by
    apply algHom_ext
    intro i
    simp [translate, algebraMap_eq]
  exact DFunLike.congr_fun he p

theorem translate_ne_zero (ξ : σ → K) {p : MvPolynomial σ K} (hp : p ≠ 0) :
    translate ξ p ≠ 0 := by
  intro hz
  apply hp
  rw [← translate_inverse ξ p, hz, map_zero]

theorem translate_degree_le (ξ : σ → K) (p : MvPolynomial σ K) :
    (translate ξ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply (totalDegree_finset_sum _ _).trans
  refine Finset.sup_le ?_
  intro d hd
  unfold translate
  rw [aeval_monomial, algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply le_trans _ (le_totalDegree hd)
  unfold Finsupp.prod Finsupp.sum
  apply (totalDegree_finset_prod _ _).trans
  refine sum_le_sum ?_
  intro i _
  apply (totalDegree_pow _ _).trans
  have h : (X i + C (ξ i) : MvPolynomial σ K).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    simp
  simpa using (Nat.mul_le_mul_left (d i) h)

theorem translate_degree (ξ : σ → K) (p : MvPolynomial σ K) :
    (translate ξ p).totalDegree = p.totalDegree := by
  apply le_antisymm (translate_degree_le ξ p)
  have h := translate_degree_le (-ξ) (translate ξ p)
  rwa [translate_inverse] at h

/-- The expansion is taken in new variables centered at ξ. -/
def expansion (ξ : σ → K) : MvPolynomial σ K →+* MvPowerSeries σ K :=
  (coeToMvPowerSeries.ringHom).comp (translate ξ).toRingHom

/-- One regular factor suffices to bound the vanishing order of a branch.
No common choice of initial monomials on other branches is needed. -/
theorem degree_obstruction {p : MvPolynomial σ K} {ξ : σ → K}
    {z u : MvPowerSeries σ K} {s : ℕ} (hp : p ≠ 0)
    (he : expansion ξ p = z * u) (hz : Below s z) :
    s ≤ p.totalDegree := by
  have h : Below s (expansion ξ p) := he.symm ▸ hz.mul_right u
  obtain ⟨d, hd⟩ := support_nonempty.mpr (translate_ne_zero ξ hp)
  have hle : Finsupp.degree d ≤ p.totalDegree := by
    rw [← translate_degree ξ p]
    exact le_totalDegree hd
  apply le_of_not_gt
  intro hgt
  have h0 := h d (hle.trans_lt hgt)
  change MvPowerSeries.coeff d ((translate ξ p : MvPolynomial σ K) :
    MvPowerSeries σ K) = 0 at h0
  rw [coeff_coe] at h0
  exact mem_support_iff.mp hd h0

end GuardTaylor

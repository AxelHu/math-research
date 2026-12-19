import MultiplicativeConvolutions.MultilinearTaylorPolynomial
import MultiplicativeConvolutions.UniformAnalyticJet
import MultiplicativeConvolutions.PolynomialPerturbation

/-! There is a single finite space of monomials for all Taylor
polynomials of bounded degree. Continuous analytic jets with a uniform
finite-order nonvanishing condition therefore have their actual Taylor
coefficient norm uniformly bounded away from zero. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactTaylorCoefficients
open Finset Set MvPolynomial
open MultiplicativeConvolutions.MultilinearTaylorPolynomial
open MultiplicativeConvolutions.PolynomialPerturbation
open MultiplicativeConvolutions.UniformAnalyticJet

variable {I : Type*} [Fintype I] [DecidableEq I]

def Exponent (I : Type*) (M : ℕ) := {d : I→₀ℕ // d.degree≤M}

instance exponentFintype (M : ℕ) : Fintype (Exponent I M) :=
  Fintype.ofInjective (fun (v : Exponent I M) (i : I)=>⟨v.1 i,
    Nat.lt_succ_of_le ((Finsupp.le_degree i v.1).trans v.2)⟩ : Exponent I M→I→Fin (M+1))
    (fun _ _ h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))

def exponents (M : ℕ) (j : Exponent I M) : I→₀ℕ := j.1

omit [Fintype I] [DecidableEq I] in
theorem exponents_injective (M : ℕ) : Function.Injective (exponents (I:=I) M) :=
  Subtype.val_injective

theorem taylor_support_degree (f : (I→ℝ)→ℝ) (M : ℕ) (x : I→ℝ)
    {e : I→₀ℕ} (he : e∈(taylorPoly f M x).support) : e.degree≤M := by
  by_contra! h
  apply (MvPolynomial.mem_support_iff.mp he)
  simp only [taylorPoly,coeff_sum,coeff_C_mul]
  refine Finset.sum_eq_zero fun n hn=>?_
  rw [(diagonalPoly_homogeneous _).coeff_eq_zero (ne_of_gt ((Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans_lt h)),
    mul_zero]

def taylorCoefficients (f : (I→ℝ)→ℝ) (M : ℕ) (x : I→ℝ) (i : Exponent I M) : ℝ :=
  (taylorPoly f M x).coeff i.1

theorem poly_taylorCoefficients (f : (I→ℝ)→ℝ) (M : ℕ) (x : I→ℝ) :
    poly (exponents (I:=I) M) (taylorCoefficients f M x)=taylorPoly f M x := by
  classical
  ext d
  by_cases hd : d.degree≤M
  · exact coeff_poly _ (exponents_injective M) _ (⟨d,hd⟩ : Exponent I M)
  · have h : (taylorPoly f M x).coeff d=0 := by
      by_contra! H
      exact hd (taylor_support_degree f M x (MvPolynomial.mem_support_iff.mpr H))
    simp only [h,poly,coeff_sum,coeff_monomial]
    refine Finset.sum_eq_zero fun i _=>if_neg ?_
    intro hi
    exact hd (show d.degree≤M from hi ▸ i.2)

theorem continuous_taylorCoefficients {Z : Type*} [TopologicalSpace Z]
    (f : Z→(I→ℝ)→ℝ) (x : Z→(I→ℝ)) (M : ℕ)
    (hD : ∀ n≤M,Continuous (fun z=>iteratedFDeriv ℝ n (f z) (x z))) :
    Continuous (fun z=>taylorCoefficients (f z) M (x z)) := by
  apply continuous_pi
  intro i
  simp only [taylorCoefficients,taylorPoly,coeff_sum,coeff_C_mul,diagonalPoly]
  refine continuous_finset_sum _ fun n hn=>continuous_const.mul ?_
  refine continuous_finset_sum _ fun j _=>?_
  exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n=>I→ℝ) ℝ (fun k=>axis (j k))).continuous).comp
    (hD n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))).mul continuous_const

theorem nonvanishing_taylorCoefficients {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (f : Z→(I→ℝ)→ℝ) (x : Z→(I→ℝ)) (M : ℕ) (hA : ∀ z,AnalyticOn ℝ (f z) Set.univ)
    (hD : ∀ n≤M,Continuous (fun z=>iteratedFDeriv ℝ n (f z) (x z)))
    (hJet : ∀ z,∃ n≤M,iteratedFDeriv ℝ n (f z) (x z)≠0) :
    ∃ a : ℝ,0<a ∧ ∀ z,a≤‖taylorCoefficients (f z) M (x z)‖ := by
  have hp (z : Z) : 0<‖taylorCoefficients (f z) M (x z)‖ := by
    apply norm_pos_iff.mpr
    intro h0
    obtain ⟨n,hn,hN⟩ := hJet z
    apply taylorPoly_ne_zero_of_jet (f z) (hA z) (x z) hn hN
    rw [←poly_taylorCoefficients,h0]
    simp [poly]
  obtain ⟨_,a,ha,H⟩ := compact_uniform_nonzero_order
    (fun _ z=>‖taylorCoefficients (f z) M (x z)‖)
    (fun _=>(continuous_taylorCoefficients f x M hD).norm)
    (fun z=>⟨0,hp z⟩)
  exact ⟨a,ha,fun z=>let ⟨_,_,hz⟩ := H z; hz⟩


end MultiplicativeConvolutions.CompactTaylorCoefficients

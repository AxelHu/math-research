module

public import CommutingLifts.FilteredTrianglesProduct

/-!
# Exact lifting of the moving scalar equations

The factors can move by arbitrary polynomial perturbations. The theorem
constructs a polynomial solution with all the prescribed quotient jets,
also for zero exponents. No assumption of comaximality is used.

The remaining steps of the independent variables theorem, including the
common basis at a height-two prime and the global obstruction argument,
are supplied by the paper.
-/

@[expose] public section

namespace CommutingLifts.FilteredTriangles
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {σ R : Type*} [CommRing R]

variable {ι : Type*} [Fintype ι] (g : ι → MvPolynomial σ R)

/-- Exact polynomial solutions of all the factor equations lift prescribed
    simultaneous jets when the product is a least common multiple of the
    constant terms and each of them is regular. -/
theorem simultaneous_lift
    (regular : ∀ i, IsLeftRegular (constantCoeff (g i)))
    (meet : ∀ c : R, (∀ i, constantCoeff (g i) ∣ c) → constantCoeff (∏ i, g i) ∣ c)
    (n : ℕ) (x : Jet σ R n) (u : ι → Jet σ R n)
    (hu : ∀ i, x = jet n (g i) * u i) :
    ∃ p : MvPolynomial σ R, ∃ v : ι → MvPolynomial σ R,
      jet n p = x ∧ ∀ i, p = g i * v i ∧ jet n (v i) = u i := by
  obtain ⟨w,rfl⟩ := jet_surj n x
  obtain ⟨q,hq⟩ := product_dvd_of_dvd g regular meet n w fun i => ⟨u i,hu i⟩
  obtain ⟨m,rfl⟩ := jet_surj n q
  let p := (∏ i, g i) * m
  have hp : jet n p = jet n w := (map_mul ..).trans hq.symm
  have dv (i) : g i ∣ p := dvd_mul_of_dvd_left (dvd_prod_of_mem g (mem_univ i)) _
  refine ⟨p,fun i => (dv i).choose,hp,fun i => ⟨(dv i).choose_spec,?_⟩⟩
  apply cancel_jet (regular i)
  change jet _ (g i) * jet _ (dv i).choose = jet _ (g i) * u i
  rw [← map_mul,← (dv i).choose_spec,hp,hu i]

variable [IsDomain R] [DecompositionMonoid R]

theorem product_dvd_iff
    (nz : ∀ i, constantCoeff (g i) ≠ 0)
    (rel : Pairwise fun i j => IsRelPrime (constantCoeff (g i)) (constantCoeff (g j)))
    (n : ℕ) (x : Jet σ R n) :
    jet n (∏ i, g i) ∣ x ↔ ∀ i, jet n (g i) ∣ x := by
  constructor
  · exact fun h i => dvd_trans (map_dvd _ (dvd_prod_of_mem g (mem_univ i))) h
  · obtain ⟨p,rfl⟩ := jet_surj n x
    apply product_dvd_of_dvd g
    · exact fun i _ _ h => mul_left_cancel₀ (nz i) h
    · intro c hc
      rw [map_prod]
      exact Fintype.prod_dvd_of_isRelPrime (s := fun i => constantCoeff (g i)) rel hc

/-- The coordinate lifting problem with prescribed jump indices. -/
theorem lift_powers
    (nz : ∀ i, constantCoeff (g i) ≠ 0)
    (rel : Pairwise fun i j => IsRelPrime (constantCoeff (g i)) (constantCoeff (g j)))
    (a : ι → ℕ) (n : ℕ) (x : Jet σ R n) (u : ι → Jet σ R n)
    (hu : ∀ i, x = jet n (g i) ^ a i * u i) :
    ∃ p : MvPolynomial σ R, ∃ v : ι → MvPolynomial σ R,
      jet n p = x ∧ ∀ i, p = g i ^ a i * v i ∧ jet n (v i) = u i := by
  apply simultaneous_lift (fun i => g i ^ a i) _ _ n x u
  · intro i
    rw [map_pow]
    exact hu i
  · intro i
    rw [map_pow]
    exact fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (nz i)) h
  · intro c hc
    rw [map_prod]
    refine Fintype.prod_dvd_of_isRelPrime (s := fun i => constantCoeff (g i ^ a i)) ?_ hc
    intro i j h
    simp only [Function.onFun,map_pow]
    exact (rel h).pow

end
end CommutingLifts.FilteredTriangles

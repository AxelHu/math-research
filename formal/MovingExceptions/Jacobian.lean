import MovingExceptions.Initial
import MovingExceptions.Pivots

/-! Leading exponents cannot have larger rank than the evaluated
Jacobian. The evaluation is generic in the precise sense of injectivity
of the polynomial ring homomorphism. -/
namespace MovingExceptions
open MvPolynomial Submodule Module

variable {σ ι F K : Type*} [Field F] [Field K] [Fintype σ]
  (m : MonomialOrder σ) (φ : MvPolynomial σ F →+* K)

noncomputable def initialVector (p : MvPolynomial σ F) : σ → F :=
  fun i => (m.degree p i : F)

noncomputable def gradAt (p : MvPolynomial σ F) : σ → K :=
  fun i => φ (pderiv i p)

theorem lift_initial_independence [Fintype ι] (hφ : Function.Injective φ)
    (p : ι → MvPolynomial σ F)
    (h : LinearIndependent F (fun j => initialVector m (p j))) :
    LinearIndependent K (fun j => gradAt φ (p j)) := by
  classical
  obtain ⟨c,hc⟩ := independent_coordinates h
  have hp (j : ι) : p j ≠ 0 := by
    intro he
    apply h.ne_zero j
    rw [he]
    ext i
    simp [initialVector]
  let u (j : ι) := Units.mk0 (m.leadingCoeff (p j))
    (m.leadingCoeff_ne_zero_iff.mpr (hp j))
  let M : Matrix ι ι F :=
    Matrix.of fun i j => (m.degree (p j) (c i) : F) * m.leadingCoeff (p j)
  have hM : LinearIndependent F M.col := by
    convert hc.units_smul u using 1
    ext j i
    simp [M,Matrix.col,initialVector,u,Units.smul_def,mul_comm]
  have hdet : M.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hM)).ne_zero
  let P : Matrix ι ι (MvPolynomial σ F) :=
    Matrix.of fun i j => X (c i) * pderiv (c i) (p j)
  have hP : P.det ≠ 0 := by
    intro h0
    apply hdet
    have eq : coeff (∑ j, m.degree (p j)) P.det = M.det := log_det_coeff m p c
    rw [← eq,h0,coeff_zero]
  have hmap : (φ.mapMatrix P).det ≠ 0 := by
    rw [← φ.map_det]
    exact fun he => hP (hφ (he.trans (map_zero φ).symm))
  let g : (σ → K) →ₗ[K] (ι → K) :=
    LinearMap.pi fun i => φ (X (c i)) • (LinearMap.proj (c i))
  apply LinearIndependent.of_comp g
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero hmap
  convert hi using 1
  ext j i
  change φ (X (c i)) * φ (pderiv (c i) (p j)) = φ (X (c i) * pderiv (c i) (p j))
  exact (map_mul φ _ _).symm

theorem initial_rank (hφ : Function.Injective φ) (S : Set (MvPolynomial σ F))
    (W : Submodule K (σ → K)) (hg : ∀ p ∈ S, gradAt φ p ∈ W) :
    finrank F (span F (initialVector m '' S)) ≤ finrank K W := by
  classical
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent F (initialVector m '' S)
  haveI := hi.finite
  letI := Fintype.ofFinite b
  choose p hp eq using fun u : b => hb u.property
  have h : LinearIndependent F (fun u => initialVector m (p u)) := by
    simp_rw [eq]
    exact hi
  have hv := lift_initial_independence m φ hφ p h
  let v (u : b) : W := ⟨gradAt φ (p u),hg _ (hp u)⟩
  have hl : LinearIndependent K v := LinearIndependent.of_comp W.subtype hv
  rw [← he,← basis_card b hi]
  exact hl.fintype_card_le_finrank

end MovingExceptions

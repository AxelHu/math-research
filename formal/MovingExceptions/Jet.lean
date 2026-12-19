import MovingExceptions.DegreeBound

/-! Differential loss for a coefficient family containing a polynomial
coordinate slice. The only evaluation hypothesis is algebraic independence
of the regular coordinates. -/
namespace MovingExceptions

open MvPolynomial Submodule Module

variable {σ F K E W : Type*} [Fintype σ] [Field F] [CharZero F] [Field K]
  [AddCommGroup E] [Module K E] [Module F E] [FiniteDimensional K E]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

theorem preimage_dimension (T : (σ → K) →ₗ[K] E) (A : Submodule K E) :
    finrank K (A.comap T) ≤ Fintype.card σ - (finrank K T.range - finrank K A) := by
  have h := finite_rank_nullity T (A.comap T)
  rw [inf_eq_right.mpr T.ker_le_comap] at h
  have h₁ := finrank_mono (map_comap_le T A)
  have h₂ := T.finrank_range_add_finrank_ker
  rw [finrank_pi] at h₂
  have h₃ := (A.comap T).finrank_le
  rw [finrank_pi] at h₃
  omega

omit [CharZero F] in
theorem slice_loss {Q : Type*} [AddCommGroup Q] [Module F Q]
    (P Z : Submodule F W) (f : P →ₗ[F] Q) (hf : Function.Injective f)
    {n n' : ℕ} (hn : n ≤ finrank F P)
    (h : finrank F ((Z.comap P.subtype).map f) ≤ n') :
    n - n' + finrank F Z ≤ finrank F W := by
  have hi := finite_injection f (Z.comap P.subtype)
    (fun x _ hx => hf (hx.trans (map_zero _).symm))
  have hj := finite_injection P.subtype (Z.comap P.subtype)
    (fun x _ hx => Subtype.ext hx)
  rw [map_comap_subtype] at hj
  have ht := finrank_sup_add_finrank_inf_eq P Z
  have hu := (P ⊔ Z : Submodule F W).finrank_le
  have hz := Z.finrank_le
  omega

/-- A single statement for a slice of ordinary polynomials (o=1)
or of forms (o=0). The restricted Jacobian factors as T after taking
the gradient in r regular coordinates. -/
theorem jet_loss {d o : ℕ}
    (P : Submodule F W) (f : P →ₗ[F] MvPolynomial σ F)
    (hf : Function.Injective f) (hn : count d o (Fintype.card σ) ≤ finrank F P)
    (hp : (o = 1 ∧ ∀ x, (f x).totalDegree ≤ d+1) ∨
          (o = 0 ∧ ∀ x, IsHomogeneous (f x) (d+1)))
    (m : MonomialOrder σ) (φ : MvPolynomial σ F →+* K) (hφ : Function.Injective φ)
    (D : W →ₗ[F] E) (T : (σ → K) →ₗ[K] E)
    (chain : ∀ x : P, D x.val = T (gradAt φ (f x)))
    (A : Submodule K E) (Z : Submodule F W) (hz : ∀ x ∈ Z, D x ∈ A) :
    loss d o (Fintype.card σ) (finrank K T.range - finrank K A) + finrank F Z ≤
      finrank F W := by
  let S := (Z.comap P.subtype).map f
  have hgrad (p) (hp : p ∈ S) : gradAt φ p ∈ A.comap T := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    rw [mem_comap,← chain]
    exact hz x.val hx
  apply slice_loss P Z f hf hn
  refine le_trans ?_ (count_mono d o (preimage_dimension T A))
  rcases hp with ⟨rfl,hord⟩ | ⟨rfl,hform⟩
  · apply ordinary_dimension m φ hφ S _ hgrad
    intro p h
    obtain ⟨x,_,rfl⟩ := mem_map.mp h
    exact hord x
  · apply forms_dimension m φ hφ S _ hgrad
    intro p h
    obtain ⟨x,_,rfl⟩ := mem_map.mp h
    exact hform x

end MovingExceptions

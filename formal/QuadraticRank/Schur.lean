import QuadraticRank.Powers

/-! The two normalized Jacobian blocks in Section 3.
The pivot block for a homogeneous system has one extra scalar row. -/
noncomputable section
namespace QuadraticRank.Pencil
open Module
variable {K U X Y : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]

theorem schur {S : Finset K} (many : finrank K U < S.card)
    (E : End K U) (F : X →ₗ[K] U) (C : U →ₗ[K] Y) (D : X →ₗ[K] Y)
    (h : ∀ x ∈ S, finrank K (block E F C D x).range ≤ finrank K U) :
    D = 0 ∧ (∀ v, C (F v) = 0) ∧ ∀ v, C (E (F v)) = 0 := by
  obtain ⟨hd,hpow⟩ := finite_test many E F C D h
  exact ⟨hd,hpow 0,by simpa only [pow_one] using hpow 1⟩

def bordered (a : U) (r : U →ₗ[K] K) (E : End K U) : End K (K × U) :=
  ((0 : End K K).coprod r).prod (((LinearMap.id : End K K).smulRight a).coprod E)

theorem homogeneous_schur {S : Finset K} (many : 1 + finrank K U < S.card)
    (a : U) (r : U →ₗ[K] K) (E : End K U) (F : X →ₗ[K] U) (c : Y)
    (C : U →ₗ[K] Y) (D : X →ₗ[K] Y)
    (h : ∀ x ∈ S, finrank K (block (bordered a r E) ((0 : X →ₗ[K] K).prod F)
      (((LinearMap.id : End K K).smulRight c).coprod C) D x).range ≤ 1 + finrank K U) :
    D = 0 ∧ (∀ v, C (F v) = 0) ∧ ∀ v, C (E (F v)) + r (F v) • c = 0 := by
  have size : finrank K (K × U) = 1 + finrank K U := by
    rw [finrank_prod,finrank_self]
  rw [← size] at h many
  obtain ⟨hd,h₁,h₂⟩ := schur many (bordered a r E) ((0 : X →ₗ[K] K).prod F)
    (((LinearMap.id : End K K).smulRight c).coprod C) D h
  refine ⟨hd,?_,?_⟩
  · simpa using h₁
  · simpa [bordered,add_comm] using h₂

omit [FiniteDimensional K U] [FiniteDimensional K X] in
/-- At any test with nonzero scalar row on an input, the last
condition determines the omitted column uniquely. -/
theorem determined (r : U →ₗ[K] K) (E : End K U) (F : X →ₗ[K] U)
    (C : U →ₗ[K] Y) (c d : Y)
    (nonzero : ∃ v, r (F v) ≠ 0)
    (hc : ∀ v, C (E (F v)) + r (F v) • c = 0)
    (hd : ∀ v, C (E (F v)) + r (F v) • d = 0) : c = d := by
  obtain ⟨v,hv⟩ := nonzero
  exact smul_right_injective Y hv (add_left_cancel ((hc v).trans (hd v).symm))

end QuadraticRank.Pencil

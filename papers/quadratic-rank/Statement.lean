import QuadraticRank

/-! Independent uses of the library. The finite pencil certificate
is stated over an arbitrary field. The weighted minimum is stated
directly for real weights, before extracting the capacity profile. -/
noncomputable section
namespace QuadraticRank.Statements
open Module Pencil

section Pencils

variable {K U X Y : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]

theorem rank_equivalence (S : Finset K) (many : finrank K U < S.card)
    (E : End K U) (F : X →ₗ[K] U) (C : U →ₗ[K] Y) (D : X →ₗ[K] Y) :
    (∀ x ∈ S, finrank K (block E F C D x).range ≤ finrank K U) ↔
      D = 0 ∧ ∀ n : ℕ, ∀ v, C ((E^n) (F v)) = 0 := by
  constructor
  · exact finite_test many E F C D
  · rintro ⟨hd,h⟩ x _
    exact of_powers E F C D hd h x

theorem prescribed_samples (S : Finset K) :
    ∃ (E : End K (S → K)) (D : End K K), D ≠ 0 ∧
      ∀ x : K, finrank K (block E (0 : K →ₗ[K] (S → K)) 0 D x).range ≤
        finrank K (S → K) ↔ x ∈ S := by
  refine ⟨negativeDiagonal S, LinearMap.id,?_,?_⟩
  · intro h
    exact one_ne_zero (DFunLike.congr_fun h (1:K))
  · intro x
    rw [finrank_pi,Fintype.card_coe]
    exact sharp S x

end Pencils

theorem square_costs (n : ℝ) (hn : 2 ≤ n) :
    Count.rows 0 n n (n-1) = n*(n-1)/2 + 1 ∧
    Count.rows 1 n n (n-1) = n*(n+1)/2 + 1 ∧
    ∀ b, Count.rows b n n (n-1) < Count.inputs b n n (n-1) := by
  refine ⟨?_,?_,fun b => (Count.square hn b).2⟩
  · rw [(Count.square hn 0).1]
    unfold Count.M
    ring
  · rw [(Count.square hn 1).1]
    unfold Count.M
    ring

theorem source_minimum {I : Type*} [Fintype I] (α : I → ℝ) (k e : ℤ)
    (hk : 1 ≤ k) (he : 0 ≤ e)
    (mass : (k : ℝ) < ∑ i, α i) (small : ∀ i, α i ≤ 1) :
    let P := Source.profile α hk mass small
    (P.allCosts e).min' (P.allCosts_nonempty e) =
    (P.shortlist e).min' (P.shortlist_nonempty e) := by
  intro P
  exact P.reduced_minimum he

theorem four_observations :
    (Example.data.allCosts 1).min' (Example.data.allCosts_nonempty 1) = 108 ∧
    (Example.data.allCosts 0).min' (Example.data.allCosts_nonempty 0) = 100 :=
  Example.minima

#check Count.estimate
#check Pencil.homogeneous_schur
#print axioms rank_equivalence
#print axioms prescribed_samples
#print axioms square_costs
#print axioms source_minimum
#print axioms four_observations

end QuadraticRank.Statements

import KleinGame.Words
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Recovering a local operator from a signed tensor equation

Sites may have different finite dimensions. The full rank condition
is imposed only at the site whose dimension is to be bounded. It says
that the slices obtained by fixing all other indices span the local
vector space.
-/

noncomputable section
namespace KleinGame.Lower

variable {X : Q → Type}

abbrev Mat (S : Type) := Matrix S S ℂ
abbrev Labels (X : Q → Type) := (i : Q) → X i
abbrev Tuple (X : Q → Type) := (i : Q) → Mat (X i)

def joint (M : Tuple X) : Mat (Labels X) :=
  Matrix.of fun y u => ∏ i, M i (y i) (u i)

def slice (ψ : Labels X → ℂ) (i : Q) (y : Labels X) : X i → ℂ :=
  fun t => ψ (Function.update y i t)

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

omit [∀ i, DecidableEq (X i)] in
theorem joint_mul (M N : Tuple X) : joint (fun i => M i * N i) = joint M * joint N := by
  apply Matrix.ext
  intro y u
  simp only [joint, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i s => M i (y i) s * N i s (u i))]
  simp only [Finset.prod_mul_distrib]

omit [∀ i, Fintype (X i)] in
theorem joint_one : joint (X := X) (fun _ => 1) = 1 := by
  apply Matrix.ext
  intro y u
  rw [joint, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = u
  · subst y
    simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [if_neg h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Matrix.one_apply, if_neg hi])

theorem joint_site (i : Q) (M : Tuple X) (h : ∀ j, j ≠ i → M j = 1)
    (ψ : Labels X → ℂ) (y : Labels X) :
    (joint M).mulVec ψ y = (M i).mulVec (slice ψ i y) (y i) := by
  let f : X i → Labels X := fun t => Function.update y i t
  have hf : Function.Injective f := by
    intro a b he
    simpa [f] using congrFun he i
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  symm
  refine Fintype.sum_of_injective f hf _ _ ?_ ?_
  · intro u hu
    have he : ∃ j, j ≠ i ∧ y j ≠ u j := by
      by_contra! hn
      apply hu
      refine ⟨u i, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        simp [f]
      simp [f, hj, hn j hj]
    obtain ⟨j,hj,hn⟩ := he
    have he : joint M y u = 0 := by
      rw [joint, Matrix.of_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [h j hj, Matrix.one_apply, if_neg hn])
    rw [he, zero_mul]
  intro t
  have he : joint M y (f t) = M i (y i) t := by
    rw [joint, Matrix.of_apply, Finset.prod_eq_single i]
    · simp [f]
    · intro j _ hj
      simp [f, hj, h j hj]
    simp
  rw [he]
  rfl

end KleinGame.Lower

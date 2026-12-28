module
public import CommutingLifts.CumulantsDegree

/-!
# Actual monomial coordinates of the finite graded pieces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Degree
open Finset MvPolynomial
open scoped Classical

variable {V W K I : Type*} [CommRing K]

/-- The exponent vectors counted by qᵃ/(1-q)^|V| in degree n. -/
abbrev Mon (V : Type*) (a n : ℕ) := {m : V →₀ ℕ // a + m.degree = n}

variable [Finite V] {a n : ℕ}

instance monType (V : Type*) [Finite V] (a n : ℕ) : Fintype (Mon V a n) := by
  have h : {m : V →₀ ℕ | a + m.degree = n}.Finite :=
    (Finsupp.finite_of_degree_le n).subset (by
      intro m hm
      change a + m.degree = n at hm
      change m.degree ≤ n
      omega)
  exact h.fintype

def build (a n : ℕ) : (Mon V a n → K) →ₗ[K] MvPolynomial V K :=
  ∑ m : Mon V a n, (monomial m.val).comp (LinearMap.proj m)

def pick (a n : ℕ) : MvPolynomial V K →ₗ[K] (Mon V a n → K) :=
  LinearMap.pi fun m => lcoeff K m.val

theorem coeff_build (x : Mon V a n → K) (m : V →₀ ℕ) :
    (build a n x).coeff m = if h : a + m.degree = n then x ⟨m,h⟩ else 0 := by
  simp only [build, LinearMap.sum_apply, LinearMap.comp_apply,LinearMap.proj_apply,
    coeff_sum,coeff_monomial]
  split
  · rename_i h
    rw [Finset.sum_eq_single_of_mem (⟨m,h⟩ : Mon V a n) (mem_univ _)]
    · simp
    · intro u _ hn
      have he : u.val ≠ m := fun h' => hn (Subtype.ext h')
      simp [he.symm]
  · rename_i h
    apply Finset.sum_eq_zero
    intro u _
    have he : u.val ≠ m := by rintro rfl; exact h u.property
    simp [he.symm]

theorem roundtrip (x : Mon V a n → K) : pick a n (build a n x) = x := by
  funext m
  change (build a n x).coeff m.val = x m
  rw [coeff_build, dite_eq_left m.property]

theorem truncate (r : MvPolynomial V K) :
    build a n (pick a n r) = slice a n r := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_build,slice]
  split
  · rename_i h
    rw [ite_eq_left (by omega),coeff_homogeneousComponent,
      ite_eq_left (by omega)]
    rfl
  · rename_i h
    split
    · rw [coeff_homogeneousComponent,ite_eq_right (by omega)]
    · rfl

theorem fixed (x : Mon V a n → K) : slice a n (build a n x) = build a n x := by
  rw [← truncate,roundtrip]

end Degree

end Cumulants

end
end CommutingLifts

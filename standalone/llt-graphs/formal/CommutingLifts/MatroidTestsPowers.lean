module
public import CommutingLifts.MatroidTestsGap
public import CommutingLifts.MatroidTestsCriterion

/-!
# The precise Higgs-lift formula and Schur positivity after division
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

universe u

open Restrictions Polynomial Cube Cube.Vertex Collisions Collisions.Labelled HRank Equiv

variable {m : ℕ}

/-- The quotient is an actual Schur expansion over the naturals. -/
def AfterDivision (r k : ℕ) (F : MvPolynomial (Fin m) ℤ[X]) : Prop :=
  ∃ H, F = MvPolynomial.C ((X-1 : ℤ[X])^k) * H ∧ Positive r H

theorem power_ne (m j : ℕ) :
    (MvPolynomial.C ((X-1 : ℤ[X])^j) : MvPolynomial (Fin m) ℤ[X]) ≠ 0 := by
  rw [Ne, MvPolynomial.C_eq_zero]
  change (X-1 : ℤ[X])^j ≠ 0
  apply pow_ne_zero
  simpa using Polynomial.X_sub_C_ne_zero (1 : ℤ)

theorem reduce {F G : MvPolynomial (Fin m) ℤ[X]} {d k : ℕ}
    (he : MvPolynomial.C ((X-1 : ℤ[X])^d) * F =
      MvPolynomial.C ((X-1 : ℤ[X])^(d+k)) * G) :
    F = MvPolynomial.C ((X-1 : ℤ[X])^k) * G := by
  apply mul_left_cancel₀ (power_ne m d)
  rw [he,pow_add,map_mul,mul_assoc]

namespace Placed


variable {U I : Type u} [Fintype U] [LinearOrder I] {K W : Type*}
    [Field K] [AddCommGroup W] [Module K W]
    {ρ : Perm U →* Module.End K W} {s n d e k : ℕ}
    {A : Vertex n → Labelled I} {c : I → Clr s} {T : Groups s n}


variable [CharZero K] (H : Placed A ρ c T) (B : Graphic s d) (Q : Graphic s e)
    (h : Below B.M Q.M)

include H

theorem divide (hk : d+k ≤ e) (hg : T.Gap B Q k) (m : ℕ) :
    Changes.mixed A c B m = MvPolynomial.C ((X-1 : ℤ[X])^k) *
      Changes.mixed A c (B.lift Q h hk) m :=
  reduce (Changes.same_numerator c B (B.lift Q h hk) H.labels H.locality
    (T.hit_iff B Q h hk hg) m)

include h in
theorem divided (hq : T.Independent Q) (ht : T.Nullity B k) (m : ℕ) :
    AfterDivision (Fintype.card U) k (Changes.mixed A c B m) := by
  have hg := T.nullity_gap B Q hq ht
  have hk := T.rank_gap B Q h hg
  exact ⟨_, H.divide B Q h hk hg m, H.positive _ (T.lift_ready B Q h hk hq ht) m⟩

end Placed

end MatroidTests

end
end CommutingLifts

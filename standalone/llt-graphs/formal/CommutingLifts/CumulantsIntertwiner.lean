module
public import CommutingLifts.CumulantsActual

/-!
# Intertwiners between arbitrary word stocks on the source splines
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Stock
open Equiv Matrix MvPolynomial Finset
open scoped Classical

variable {V L M N K : Type*} [CommRing K] {A : Stock V L} {B : Stock V M} {D : Stock V N}

/-- Equivariance for the right action on positions. -/
def Natural (A : Stock V L) (B : Stock V M) (P : Matrix B.Word A.Word K) : Prop :=
  ∀ τ y x, P (B.act y τ) (A.act x τ) = P y x

def orbit (A : Stock V L) (τ : Perm V) : Perm A.Word where
  toFun w := A.act w τ
  invFun w := A.act w τ⁻¹
  left_inv w := by dsimp only; rw [← act_mul,mul_inv_cancel,act_one]
  right_inv w := by dsimp only; rw [← act_mul,inv_mul_cancel,act_one]

variable {P : Matrix B.Word A.Word K} {Q : Matrix D.Word B.Word K}

theorem Natural.id (A : Stock V L) [DecidableEq A.Word] :
    Natural A A (1 : Matrix A.Word A.Word K) := by
  intro τ y x
  have he : A.act y τ = A.act x τ ↔ y = x := (A.orbit τ).injective.eq_iff
  simp [Matrix.one_apply,he]

theorem Natural.add {P' : Matrix B.Word A.Word K}
    (h : Natural A B P) (k : Natural A B P') : Natural A B (P + P') :=
  fun τ y x => by rw [Matrix.add_apply,Matrix.add_apply,h τ,k τ]

theorem Natural.scale (h : Natural A B P) (c : K) : Natural A B (c • P) :=
  fun τ y x => by rw [Matrix.smul_apply,Matrix.smul_apply,h τ]

theorem Natural.sum {I : Type*} (s : Finset I) (p : I → Matrix B.Word A.Word K)
    (hp : ∀ i ∈ s, Natural A B (p i)) : Natural A B (∑ i ∈ s, p i) := by
  intro τ y x
  rw [Matrix.sum_apply,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i hi => hp _ hi τ y x

theorem Natural.compose [Fintype B.Word] (h : Natural B D Q) (k : Natural A B P) :
    Natural A D (Q * P) := by
  intro τ y x
  rw [Matrix.mul_apply,Matrix.mul_apply]
  symm
  refine Fintype.sum_equiv (B.orbit τ) _ _ ?_
  intro z
  change _ = Q _ (B.act z τ) * P (B.act z τ) _
  rw [h τ,k τ]

def actOn {X : Type*} [Fintype A.Word] (P : Matrix B.Word A.Word K)
    (f : A.Word → MvPolynomial X K) : B.Word → MvPolynomial X K :=
  (P.map MvPolynomial.C) *ᵥ f

theorem acted {X : Type*} [Fintype A.Word] (P : Matrix B.Word A.Word K)
    (f : A.Word → MvPolynomial X K) (y : B.Word) :
    actOn (A := A) (B := B) P f y = ∑ x, C (P y x) * f x := rfl

theorem Natural.move {X : Type*} [Fintype A.Word] (h : Natural A B P)
    (f : A.Word → MvPolynomial X K) (y : B.Word) (τ : Perm V) :
    actOn (A := A) (B := B) P f (B.act y τ) =
      ∑ x, C (P y x) * f (A.act x τ) := by
  rw [acted]
  symm
  refine Fintype.sum_equiv (A.orbit τ) _ _ ?_
  intro x
  change _ = C (P _ (A.act x τ)) * f (A.act x τ)
  rw [h τ]

theorem Natural.spline [Fintype A.Word] [LinearOrder V] (h : Natural A B P)
    {E : V → V → Prop} {f : A.Word → MvPolynomial V K} (hf : A.Spl E f) :
    B.Spl E (actOn (A := A) (B := B) P f) := by
  intro i j he y
  rw [h.move,acted,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro x _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (hf i j he x) _

end Stock

end Cumulants

end
end CommutingLifts

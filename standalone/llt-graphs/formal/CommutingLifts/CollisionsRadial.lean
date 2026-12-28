module
public import CommutingLifts.CollisionsCentered

/-!
# Restriction of homogeneous generators to the difference coordinate
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions MvPolynomial Matrix
open scoped Classical
namespace Bridge

variable {K T V C L : Type*} [LinearOrder T]
    [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (A : Stock V L)


section
variable {U : Type*} {R : Type*} [CommRing R]

/-- Homogeneous scaling with a polynomial, even if its coefficients
do not contain a field. -/
theorem radial {p : MvPolynomial U R} {n : ℕ} (hp : p.IsHomogeneous n)
    (t : MvPolynomial U R) (v : U → MvPolynomial U R) :
    aeval (t • v) p = t ^ n * aeval v p := by
  simp only [aeval_def,eval₂_eq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_pow,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hp.degree_eq_sum_deg_support hd,mul_left_comm]

theorem substitute_constants (p : MvPolynomial U R) (u : U → R) :
    aeval (MvPolynomial.C ∘ u) p = MvPolynomial.C (σ := U) (eval u p) := by
  simp only [aeval_def,eval₂_eq,eval_eq,Function.comp_apply,map_sum,map_mul,map_prod,map_pow]
  rfl

theorem constant {p : MvPolynomial U R} (hp : p.IsHomogeneous 0) :
    p = MvPolynomial.C (eval 0 p) := by
  have h := radial hp 0 X
  rw [zero_smul,pow_zero,one_mul,aeval_X_left_apply] at h
  rw [← substitute_constants,show MvPolynomial.C ∘ (0 : U → R) =
    (0 : U → MvPolynomial U R) by funext i; exact map_zero _,h]

theorem fix_constant {p : MvPolynomial U R} (hp : p.IsHomogeneous 0)
    (f : MvPolynomial U R →ₐ[R] MvPolynomial U R) : f p = p := by
  refine (congrArg f (constant hp)).trans ?_
  exact (f.commutes _).trans (constant hp).symm

end

def point (K : Type*) [CommRing K] (e : Edge T) (i : T) : K := if i = e.val.1 then 1 else 0

omit [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem on_line {p : MvPolynomial T K} {n : ℕ} (hp : p.IsHomogeneous n) (e : Edge T) :
    center K (line e) p = delta K e ^ n * MvPolynomial.C (eval (point K e) p) := by
  have h : (fun i => (X i : MvPolynomial T K) - X (line e i)) =
      delta K e • (MvPolynomial.C ∘ point K e) := by
    funext i
    by_cases hi : i = e.val.1 <;> simp [line,delta,point,hi]
  rw [center,h,radial hp,substitute_constants]

omit [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem eval_delta (e : Edge T) : eval (point K e) (delta K e) = 1 := by
  simp [delta,point,e.property.ne.symm]

end Bridge

end Collisions

end
end CommutingLifts

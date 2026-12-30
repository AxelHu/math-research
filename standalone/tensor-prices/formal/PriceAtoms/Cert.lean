module

public import PriceCore.Basic

/-!
# Finite certificates for the atomic cost

The scale rule is reversible. Encoding both directions makes exact
homogeneity available without imposing an inverse law on the presentation
of nonzero tensors. Closure under products follows from the model laws.
-/

@[expose] public section
namespace PhasePrices

open Real

variable {T : Type*} [CommMonoid T]

/-- A finite derivation of an upper bound in linear units.
There is no product constructor: support functions need not satisfy a
product inequality. -/
inductive Cert (S : Model T) (M : Submonoid T) (f : M → ℝ) : T → ℝ → Prop
  | atom (u : M) : Cert S M f u (exp (f u))
  | step {x y : T} {a : ℝ} (h : S.step x y) :
      Cert S M f x a → Cert S M f y a
  | scale (r : ℝ) {x : T} {a : ℝ} :
      Cert S M f x a → Cert S M f (S.scale r x) (exp r * a)
  | unscale (r : ℝ) {x : T} {a : ℝ} :
      Cert S M f (S.scale r x) a → Cert S M f x (exp (-r) * a)
  | sum {x y z : T} {a b : ℝ} (h : S.sum x y z) :
      Cert S M f x a → Cert S M f y b → Cert S M f z (a+b)

/-- Every input admits a finite atomic expansion. -/
def AtomicCover (S : Model T) (M : Submonoid T) (f : M → ℝ) : Prop :=
  ∀ x : T, ∃ a, Cert S M f x a

variable {S : Model T} {M : Submonoid T} {f : M → ℝ}
variable {x y : T} {a b : ℝ}

theorem Cert.pos (h : Cert S M f x a) : 0 < a := by
  induction h with
  | atom u => exact exp_pos _
  | step _ _ ih => exact ih
  | scale r _ ih => exact mul_pos (exp_pos r) ih
  | unscale r _ ih => exact mul_pos (exp_pos (-r)) ih
  | sum _ _ _ ih ik => exact add_pos ih ik

/-- To transport all derivations along multiplication by y, only the
generator cases need to be checked. -/
theorem Cert.transport (h : Cert S M f x a)
    (atoms : ∀ u : M, Cert S M f (y * u) (b * exp (f u))) :
    Cert S M f (y * x) (b * a) := by
  induction h with
  | atom u => exact atoms u
  | step he _ ih => exact .step (S.step_mul y he) ih
  | scale r _ ih =>
    rw [← S.scale_mul, mul_left_comm b]
    exact .scale r ih
  | unscale r _ ih =>
    rw [← S.scale_mul] at ih
    rw [mul_left_comm b]
    exact .unscale r ih
  | sum he _ _ ih ik =>
    rw [mul_add]
    exact .sum (S.sum_mul y he) ih ik

theorem Cert.atom_mul (h : Cert S M f x a) (hf : AdditivePrice f) (u : M) :
    Cert S M f (u * x) (exp (f u) * a) := by
  apply h.transport
  intro v
  have hw : Cert S M f ((u*v : M) : T) (exp (f (u*v))) := .atom _
  rw [hf,exp_add] at hw
  exact hw

theorem Cert.mul (hx : Cert S M f x a) (hy : Cert S M f y b)
    (hf : AdditivePrice f) : Cert S M f (x*y) (a*b) := by
  apply hy.transport
  intro u
  rw [mul_comm x,mul_comm a]
  exact hx.atom_mul hf u

theorem atom_price_unit (hf : AdditivePrice f) : f 1 = 0 := by
  have h := hf 1 1
  rw [one_mul] at h
  linarith

end PhasePrices

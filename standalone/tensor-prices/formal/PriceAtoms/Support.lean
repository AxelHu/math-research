module

public import PriceAtoms.Cert

/-!
# Lower bounds from separating support functions

The shape laws of a support function are independent of the prices.
A single exponential comparison on the distinguished submonoid is the
only additional input used to certify the cost of its atoms.
-/

@[expose] public section
namespace PhasePrices

open Real

variable {T : Type*} [CommMonoid T]

structure AtomSupport (S : Model T) (M : Submonoid T) (L : M → T → ℝ) : Prop where
  nonneg (u : M) (x : T) : 0 ≤ L u x
  self (u : M) : L u u = 1
  mono (u : M) {x y : T} : S.step x y → L u y ≤ L u x
  scale (u : M) (r : ℝ) (x : T) : L u (S.scale r x) = exp r * L u x
  tri (u : M) {x y z : T} : S.sum x y z → L u z ≤ L u x + L u y

def AtomComparison {M : Submonoid T} (f : M → ℝ) (L : M → T → ℝ) : Prop :=
  ∀ u v : M, L u v ≤ exp (f v - f u)

variable {S : Model T} {M : Submonoid T} {f : M → ℝ} {L : M → T → ℝ}
variable {x : T} {a : ℝ}

theorem Cert.support (h : Cert S M f x a) (hs : AtomSupport S M L)
    (hc : AtomComparison f L) (u : M) : exp (f u) * L u x ≤ a := by
  induction h with
  | atom v =>
    rw [mul_comm, ← le_div_iff₀ (exp_pos _), ← exp_sub]
    exact hc u v
  | step he _ ih =>
    exact (mul_le_mul_of_nonneg_left (hs.mono u he) (exp_pos _).le).trans ih
  | scale r _ ih =>
    rw [hs.scale,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ih (exp_pos _).le
  | unscale r _ ih =>
    rw [hs.scale,mul_left_comm] at ih
    rw [exp_neg, inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm _ (exp r)]
    exact ih
  | sum he _ _ ih ik =>
    refine (mul_le_mul_of_nonneg_left (hs.tri u he) (exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add ih ik

theorem Cert.lower (h : Cert S M f x a) (hf : AdditivePrice f)
    (hs : AtomSupport S M L) (hc : AtomComparison f L) :
    exp (S.lower x) ≤ a := by
  have he := (Cert.step (S.project x) h).support hs hc 1
  rw [hs.scale,atom_price_unit hf,exp_zero,one_mul] at he
  have h1 : L 1 1 = 1 := hs.self 1
  rwa [h1,mul_one] at he

end PhasePrices

module
public import CommutingLifts.FusionCartierFrobenius

/-!
# Affine change of variables for rational Cartier operators
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {K : Type*} [Field K]

/-- The trace is additive and pulls through a p-th power, with p=n+1. -/
def CartierLaw (C : K →+ K) (n : ℕ) : Prop :=
  ∀ u z, C (u^(n+1)*z) = u*C z

def LowVanish (C : K →+ K) (E : Subfield K) (x : K) (n : ℕ) : Prop :=
  ∀ c ∈ E, ∀ i < n, C (c*x^i) = 0

variable {C D : K →+ K} {E : Subfield K} {x a b : K} {n : ℕ}

theorem affine_top (hz : LowVanish C E x n) (ha : a ∈ E) (hb : b ∈ E)
    (c : K) (hc : c ∈ E) (i j : ℕ) (h : i+j ≤ n) :
    C (c*x^i*(a*x+b)^j) = C ((c*a^j)*x^(i+j)) := by
  induction j generalizing c i with
  | zero => simp
  | succ j ih =>
    rw [show c*x^i*(a*x+b)^(j+1) =
        c*a*x^(i+1)*(a*x+b)^j + c*b*x^i*(a*x+b)^j by ring,
      map_add, ih _ (E.mul_mem hc ha) (i+1) (by omega),
      ih _ (E.mul_mem hc hb) i (by omega)]
    rw [hz _ (E.mul_mem (E.mul_mem hc hb) (E.pow_mem ha j)) _ (by omega), add_zero,
      show i+1+j = i+(j+1) by omega, pow_succ', ← mul_assoc]

/-- The same residue functional in the other variables appears at both
tops. No compatibility for mixed rational functions is assumed. -/
theorem affine_trace (hC : CartierLaw C n)
    (hz : LowVanish C E x n) (hd : LowVanish D E (a*x+b) n)
    (ht : ∀ c ∈ E, C (c*x^n) = D (c*(a*x+b)^n))
    (ha : a ∈ E) (hb : b ∈ E) (c : K) (hc : c ∈ E) (j : ℕ) (hj : j ≤ n) :
    C (a * (c*(a*x+b)^j)) = a * D (c*(a*x+b)^j) := by
  have he := affine_top hz ha hb (a*c) (E.mul_mem ha hc) 0 j (by omega)
  simp only [pow_zero, mul_one, zero_add, mul_assoc] at he
  rw [he]
  rcases lt_or_eq_of_le hj with h | rfl
  · rw [hd c hc j h, mul_zero, ← mul_assoc c, ← mul_assoc a (c*a^j)]
    exact hz _ (E.mul_mem ha (E.mul_mem hc (E.pow_mem ha j))) j h
  rw [show a * (c * (a^j * x^j)) = a^(j+1)*(c*x^j) by ring, hC, ht c hc]

theorem affine_change (hC : CartierLaw C n) (hD : CartierLaw D n)
    (hz : LowVanish C E x n) (hd : LowVanish D E (a*x+b) n)
    (ht : ∀ c ∈ E, C (c*x^n) = D (c*(a*x+b)^n))
    (ha : a ∈ E) (hb : b ∈ E) {f : K}
    (hf : f ∈ Subfield.closure (insert (a*x+b) (E : Set K))) :
    C (a*f) = a*D f := by
  have hs : PowerSpan E (a*x+b) n f := PowerSpan.of_closure hf
  clear hf
  induction hs with
  | add _ _ ih ih' =>
    rw [mul_add, map_add, ih, ih', map_add, mul_add]
  | atom q c j hc hj =>
    rw [mul_left_comm a, hC, hD, affine_trace hC hz hd ht ha hb c hc j hj,
      mul_left_comm q]

/-- Composition multiplies Jacobian factors. -/
theorem compose_change {T : K →+ K} {u v : K}
    (h : ∀ f, C (u*f) = u*D f) (h' : ∀ f, D (v*f) = v*T f) :
    ∀ f, C (u*v*f) = u*v*T f := by
  intro f
  rw [mul_assoc, h, h', mul_assoc]

/-- Apply a triangular change with Jσ equal to the product of chart variables. -/
theorem density_trace {J σ A : K} (hJ : J ≠ 0)
    (h : ∀ f, C (J*f) = J * D f) (hc : CartierLaw C n) (ha : J*σ = A) (f : K) :
    D (A^n*f) = C (σ^n*f) := by
  apply mul_left_cancel₀ hJ
  rw [← h, ← ha, mul_pow, show J * (J^n * σ^n * f) = J^(n+1)*(σ^n*f) by ring, hc]

end FusionCartier

end
end CommutingLifts

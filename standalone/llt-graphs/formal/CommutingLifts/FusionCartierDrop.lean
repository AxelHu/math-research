module
public import CommutingLifts.FusionCartierWeight

/-!
# The full weighted Cartier estimate for a rectified simple root
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {K : Type*} [Field K] {C : K →+ K}
variable {x u σ f : K} {E : Subfield K} {k d g n : ℕ}

/-- Two residue equations and a strict one-unit gap after division. -/
theorem residue_weight {i j : ℕ} (hi : i%(n+1) = n)
    (hj : k*(j%(n+1)) = k*n)
    (hb : 2*i + k*j ≤ (2+k)*n + (n+1)*g + n) :
    2*(i/(n+1)) + k*(j/(n+1)) ≤ g := by
  have he : 2*i + k*j =
      (2+k)*n + (n+1)*(2*(i/(n+1)) + k*(j/(n+1))) := by
    calc
      _ = 2*(i%(n+1)+(n+1)*(i/(n+1))) + k*(j%(n+1)+(n+1)*(j/(n+1))) := by
        rw [Nat.mod_add_div, Nat.mod_add_div]
      _ = _ := by rw [hi, Nat.mul_add k, hj]; ring
  by_contra hn
  have hmul := Nat.mul_le_mul_left (n+1)
    (show g+1 ≤ 2*(i/(n+1)) + k*(j/(n+1)) by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem trace_weighted (hc : CartierLaw C n) (ht : ResidueTop C E x u n k)
    (hf : Weighted E x u k d f) (hd : d ≤ (2+k)*n + (n+1)*g + n) :
    Weighted E x u k g (C f) := by
  induction hf with
  | add _ _ ih ih' =>
    rw [map_add]
    exact Weighted.add ih ih'
  | term c i j h hb =>
    rw [peel_powers hc]
    by_cases hz : C (c*x^(i%(n+1))*u^(j%(n+1))) = 0
    · rw [hz,zero_mul,zero_mul]
      exact Weighted.constant E.zero_mem
    obtain ⟨he,hi,hj⟩ := ht c h _
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) _
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) hz
    exact Weighted.term _ _ _ he (residue_weight hi hj (hb.trans hd))

/-- The degree of σ may exceed the residue drop by one. This slack
is used at the nonterminal simple roots of both series. -/
theorem stable_simple (hc : CartierLaw C n) (ht : ResidueTop C E x u n k)
    (hs : Weighted E x u k (2+k+1) σ)
    (v : Fin (n+1) → K) (hv : ∀ j, Weighted E x u k g (v j)) :
    Weighted E x u k g (C (σ^n * ∏ j, v j)) := by
  apply trace_weighted hc ht ((hs.pow n).mul (Weighted.product v hv univ))
  rw [card_univ, Fintype.card_fin]
  exact le_of_eq (by ring)

theorem stable_simple_laurent {J A : K} {D : K →+ K}
    (hJ : J ≠ 0) (ha : J*σ = A) (h : ∀ f, C (J*f) = J*D f)
    (hc : CartierLaw C n) (ht : ResidueTop C E x u n k)
    (hs : Weighted E x u k (2+k+1) σ)
    (v : Fin (n+1) → K) (hv : ∀ j, Weighted E x u k g (v j)) :
    Weighted E x u k g (D (A^n * ∏ j, v j)) := by
  rw [density_trace hJ h hc ha]
  exact stable_simple hc ht hs v hv

end FusionCartier

end
end CommutingLifts

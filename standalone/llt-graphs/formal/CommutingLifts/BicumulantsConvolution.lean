module
public import CommutingLifts.BicumulantsBoard

/-!
# An arbitrary group algebra element in factored coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix

/-- A factorization of a label convolution through a space with basis I.
A primitive projector gives a single Schur coefficient. No idempotence is
used, so one can also read ranks for arbitrary group algebra elements. -/
structure Filtered (B I K : Type*) [Fintype I] [Field K] where
  c : Perm B → K
  left : Matrix (Perm B) I K
  right : Matrix I (Perm B) K
  kernel : ∀ σ τ, (left * right) σ τ = c (τ * σ⁻¹)

namespace Filtered
variable {B G I K R : Type*} [Fintype B] [Fintype I] [Field K] [CommRing R] [Algebra K R]
  (T : Filtered B I K) (D E : Board B G R)
  (u v : I → Word B G)

def cols : Matrix (Perm B) I R := .of fun σ j => D.entry (v j) σ

def rows : Matrix I (Perm B) R :=
  .of fun i σ => ((Perm.sign σ : ℤ) : R) * D.entry (u i) σ

def forward := T.right.map (algebraMap K R) * cols D v

def backward := rows D u * T.left.map (algebraMap K R)

theorem shuffle (σ : Perm B) (j : I) :
    (T.left.map (algebraMap K R) * T.forward D v) σ j =
      ∑ g : Perm B, algebraMap K R (T.c g) * D.entry ((v j).act g) σ := by
  rw [forward,← Matrix.mul_assoc,← Matrix.map_mul,Matrix.mul_apply]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun g => ?_)
  rw [Matrix.map_apply,T.kernel]
  change _ = algebraMap K R (T.c (g * σ * σ⁻¹)) * D.entry (v j) (g * σ)
  rw [mul_inv_cancel_right]
  rfl

theorem pairing (i j : I) :
    (T.backward D u * T.forward E v) i j =
      ∑ g : Perm B, algebraMap K R (T.c g) * D.pair E (u i) ((v j).act g) := by
  rw [backward,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [T.shuffle,Finset.mul_sum,Board.pair,rows,of_apply]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro σ _
  ring

theorem divides_left (h : D.Refines E) (i j : I) :
    D.denom ∣ (T.backward D u * T.forward E v) i j := by
  rw [T.pairing]
  exact dvd_sum fun _ _ => dvd_mul_of_dvd_right (D.pair_dvd h _ _) _

theorem divides_right (h : E.Refines D) (i j : I) :
    E.denom ∣ (T.backward D u * T.forward E v) i j := by
  rw [T.pairing]
  apply dvd_sum
  intro g _
  rw [Board.pair_symm]
  exact dvd_mul_of_dvd_right (E.pair_dvd h _ _) _

end Filtered

end Bicumulants

end
end CommutingLifts

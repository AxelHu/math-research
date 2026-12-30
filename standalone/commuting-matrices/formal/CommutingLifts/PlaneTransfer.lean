module
public import CommutingLifts.PencilMinor

/-!
# Integral interpolation implies determinantal transfer
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix
open Equiv (Perm)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Exponent vectors of plane monomials. -/
abbrev Exp₂ := ℕ × ℕ

/-- The coefficients of the determinant of the monomials f. -/
def alternatingSum (f : κ → Exp₂) : (κ → Exp₂) →₀ ℤ :=
  ∑ π : Perm κ, Finsupp.single (f ∘ π) (Perm.sign π : ℤ)

/-- An integer polynomial on two lists of points which restricts to the
determinant on the identity component, and to zero on all others.
On the component σ the j-th second point equals the σ(j)-th first point.
We index the free coordinates by the second points. -/
def Interpolates (f : κ → Exp₂) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → κ → Exp₂) (c : Fin k → ℤ),
    ∀ σ : Perm κ,
      (∑ l, Finsupp.single (fun j => a l (σ j) + b l j) (c l)) =
        if σ = 1 then alternatingSum f else 0

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The crossed matrix takes its first index from the row, its second
index from the column. -/
def crossed (L : Exp₂ → Matrix ι ι R) (u v : κ → ι) (a b : κ → Exp₂) : Matrix κ κ R :=
  Matrix.of fun i j => L (a i + b j) (u i) (v j)

private def evaluate (L : Exp₂ → Matrix ι ι R) (u v : κ → ι) (σ : Perm κ) :
    ((κ → Exp₂) →₀ ℤ) →ₗ[ℤ] R :=
  Finsupp.linearCombination ℤ fun e => ∏ j, L (e j) (u (σ j)) (v j)

private theorem alternating_eval (L : Exp₂ → Matrix ι ι R) (u v : κ → ι) (f : κ → Exp₂) :
    evaluate L u v 1 (alternatingSum f) = (columns u v (L ∘ f)).det := by
  rw [← det_transpose, det_apply', alternatingSum, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [evaluate, Finsupp.linearCombination_single, zsmul_eq_mul]
  rfl

theorem transfer {f : κ → Exp₂} (hf : Interpolates f)
    (L : Exp₂ → Matrix ι ι R) (u v : κ → ι) :
    ∃ (k : ℕ) (a b : Fin k → κ → Exp₂) (c : Fin k → ℤ),
      (columns u v (L ∘ f)).det = ∑ l, (c l : R) * (crossed L u v (a l) (b l)).det := by
  classical
  obtain ⟨k, a, b, c, h⟩ := hf
  refine ⟨k, a, b, c, ?_⟩
  have hc (σ : Perm κ) :
      (∑ l, (c l : R) * ((Perm.sign σ : ℤ) : R) *
        ∏ j, L (a l (σ j) + b l j) (u (σ j)) (v j)) =
      if σ = 1 then (columns u v (L ∘ f)).det else 0 := by
    have he := congrArg (evaluate L u v σ) (h σ)
    rw [map_sum] at he
    simp only [show ∀ e x, evaluate L u v σ (Finsupp.single e x) =
      (x : ℤ) • (∏ j, L (e j) (u (σ j)) (v j)) from
      fun _ _ => Finsupp.linearCombination_single ℤ _ _, zsmul_eq_mul] at he
    simp only [mul_comm (c _ : R) ((Perm.sign σ : ℤ) : R), mul_assoc, ← Finset.mul_sum]
    rw [he]
    split_ifs with hs
    · subst σ
      simp [alternating_eval]
    · simp
  simp only [det_apply', Finset.mul_sum, ← mul_assoc, crossed, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [det_apply']

end Plane

end
end CommutingLifts

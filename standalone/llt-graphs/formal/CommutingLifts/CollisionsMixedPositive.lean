module
public import CommutingLifts.CollisionsDifference
public import CommutingLifts.CollisionsMixedScore

/-!
# Finite mixed Schur expansions with the stated denominator, including the empty alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Polynomial MvPolynomial Finset
open scoped Classical

namespace Cumulative

variable {m d r n : ℕ} {F G : MvPolynomial (Fin m) ℤ[X]}

/-- Actual, finite-alphabet Schur expansion after clearing the specified
power of the denominator. -/
def Positive (d r : ℕ) (F : MvPolynomial (Fin m) ℤ[X]) :=
  ∃ p : (Fin m → ℕ) → ℕ[X],
    (∀ a, Antitone a → schurCoeff a F = (Polynomial.X - 1)^r * lift (p a)) ∧
    F = MvPolynomial.C ((Polynomial.X - 1 : ℤ[X])^r) *
      ∑ a ∈ partitions m d, MvPolynomial.C (lift (p a)) * schurPoly ℤ[X] a

def coeff (a : Fin m → ℕ) : MvPolynomial (Fin m) ℤ[X] →+ ℤ[X] where
  toFun := schurCoeff a
  map_zero' := by simp [schurCoeff]
  map_add' _ _ := by simp [schurCoeff,mul_add]

theorem scale (p : ℤ[X]) (a : Fin m → ℕ) :
    schurCoeff a (MvPolynomial.C p * F) = p * schurCoeff a F := by
  rw [schurCoeff,mul_left_comm,MvPolynomial.coeff_C_mul]
  rfl

theorem sub_coeff (a : Fin m → ℕ) :
    schurCoeff a (F-G) = schurCoeff a F - schurCoeff a G := map_sub (coeff a) _ _

theorem Expanded.sub (hf : Expanded d F) (hg : Expanded d G) : Expanded d (F-G) := by
  unfold Expanded
  conv_lhs => rw [show F = _ from hf,show G = _ from hg,← sum_sub_distrib]
  simp only [sub_coeff,map_sub,sub_mul]

theorem mixed {f : Cube.Vertex n → MvPolynomial (Fin m) ℤ[X]}
    (h : ∀ u, Expanded d (f u)) : Expanded d (Cube.difference f) := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [Staircase.by_sides]
    exact (ih (fun u => h (.bit false u))).sub (ih (fun u => h (.bit true u)))

theorem positive (hf : Expanded d F)
    (h : ∀ a, Antitone a → ∀ j, 0 ≤ (schurCoeff a F).coeff j) : Positive d 0 F := by
  have hz : Expanded d (0 : MvPolynomial (Fin m) ℤ[X]) := by simp [Expanded,schurCoeff]
  have hh := difference (r := 0) hf hz (by
    intro a ha
    obtain ⟨p,hp⟩ := Alternant.natural _ (h a ha)
    exact ⟨p,by simpa [schurCoeff,lift] using hp.symm⟩)
  simpa [Difference,Positive,schurCoeff] using hh

theorem factor (hg : Positive d 0 G)
    (he : F = MvPolynomial.C ((Polynomial.X-1)^r : ℤ[X]) * G) : Positive d r F := by
  obtain ⟨p,hp,hs⟩ := hg
  simp only [pow_zero,map_one,one_mul] at hp hs
  exact ⟨p,fun a ha => by rw [he,scale,hp a ha],by rw [he]; exact congrArg (_ * ·) hs⟩

end Cumulative

end Collisions

end
end CommutingLifts

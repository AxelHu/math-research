module
public import CommutingLifts.CollisionsThrough
public import CommutingLifts.CumulantsSize

/-!
# Finite positive expansions with an explicit difference denominator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Polynomial Finset MvPolynomial
open scoped Classical
namespace Cumulative

variable {m d : ℕ} {F G : MvPolynomial (Fin m) ℤ[X]}


def Expanded (d : ℕ) (F : MvPolynomial (Fin m) ℤ[X]) :=
  F = ∑ a ∈ partitions m d, MvPolynomial.C (schurCoeff a F) * schurPoly ℤ[X] a

theorem of_enumeration {V : Type*} [Fintype V] (w : (V → Fin m) → ℤ[X])
    {q : ℤ[X]} (hq : q ≠ 0) (he : enumerate w = MvPolynomial.C q * F)
    (hs : Alternant.Symmetric F) : Expanded (Fintype.card V) F := by
  obtain ⟨p,hp,he⟩ := positive_expansion id w hq he hs (fun a _ => ⟨_,rfl⟩)
  refine he.trans (sum_congr rfl fun a ha => ?_)
  rw [hp a (member.mp ha).1]

theorem expanded_enumeration {V : Type*} [Fintype V] (w : (V → Fin m) → ℤ[X])
    (hs : Alternant.Symmetric (enumerate w)) : Expanded (Fintype.card V) (enumerate w) :=
  of_enumeration w one_ne_zero (by rw [map_one,one_mul]) hs

theorem Expanded.eq (hf : Expanded d F) (hg : Expanded d G)
    (he : ∀ a, Antitone a → schurCoeff a F = schurCoeff a G) : F = G := by
  refine hf.trans ((sum_congr rfl ?_).trans hg.symm)
  exact fun a ha => by rw [he a (member.mp ha).1]

def lift (p : ℕ[X]) := p.map (Nat.castRingHom ℤ)

/-- An explicit finite Schur expansion, including the exact denominator.
The exponent can be zero. -/
def Difference (d r : ℕ) (F G : MvPolynomial (Fin m) ℤ[X]) :=
  ∃ p : (Fin m → ℕ) → ℕ[X],
    (∀ a, Antitone a →
      schurCoeff a F - schurCoeff a G = (Polynomial.X - 1)^r * lift (p a)) ∧
    F - G = MvPolynomial.C ((Polynomial.X - 1 : ℤ[X])^r) *
      ∑ a ∈ partitions m d, MvPolynomial.C (lift (p a)) * schurPoly ℤ[X] a

theorem difference {r : ℕ} (hf : Expanded d F) (hg : Expanded d G)
    (he : ∀ a, Antitone a → ∃ p : ℕ[X],
      schurCoeff a F - schurCoeff a G = (Polynomial.X - 1)^r * lift p) :
    Difference d r F G := by
  have ht (a : Fin m → ℕ) : ∃ p : ℕ[X], Antitone a →
      schurCoeff a F - schurCoeff a G = (Polynomial.X - 1)^r * lift p := by
    by_cases ha : Antitone a
    · obtain ⟨p,hp⟩ := he a ha
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose p hp using ht
  refine ⟨p,hp,?_⟩
  conv_lhs => rw [show F = _ from hf,show G = _ from hg,← sum_sub_distrib]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [← sub_mul,← map_sub,hp a (member.mp ha).1,map_mul,mul_assoc]

end Cumulative

end Collisions

end
end CommutingLifts

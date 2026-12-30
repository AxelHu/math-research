module
public import CommutingLifts.MatroidTestsInversions

/-!
# Factoring the normalization in the product of restricted LLT polynomials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Grid Stock Polynomial Alternant

namespace Flats

variable {s d n : ℕ} {V C T L : Type*}
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [LinearOrder L] {g : Grid V C T} (D : g.Setting s)
    {P : Type*} [SemilatticeInf P] [OrderTop P] [Fintype P] (F : Flats s d P)

theorem enumerate_mobius {W : Type*} [Fintype W] (f : Part s → (W → Fin n) → ℤ[X]) :
    F.mobius (fun a => enumerate (f a)) =
      enumerate (fun u => F.mobius (fun a => f a u)) := by
  unfold enumerate
  rw [F.mobius_sum univ (fun u a => MvPolynomial.monomial (expVec (freq u)) (f a u))]
  refine sum_congr rfl fun u _ => ?_
  let m : ℤ[X] →+ MvPolynomial (Fin n) ℤ[X] :=
    (MvPolynomial.monomial (expVec (freq u))).toAddMonoidHom
  exact (F.map_mobius m (fun a => f a u)).symm

theorem factor {W : Type*} [Fintype W] (w : (W → Fin n) → ℤ[X]) (b : ℤ[X]) :
    enumerate (fun u => b * w u) = MvPolynomial.C b * enumerate w := by
  rw [enumerate, enumerate, mul_sum]
  exact sum_congr rfl fun u _ => by rw [MvPolynomial.C_mul_monomial]

theorem raw_eq (n : ℕ) :
    F.raw D n = MvPolynomial.C ((X-1)^d : ℤ[X]) * F.test D n := by
  trans F.mobius (fun a => enumerate (fun u : V → Fin n => D.value a u))
  · exact congrArg F.mobius (funext fun a => D.products a n)
  rw [F.enumerate_mobius (fun a => D.value a), test, ← factor]
  exact congrArg enumerate (funext fun u => (F.denominator D u).symm)

end Flats

end MatroidTests

end
end CommutingLifts

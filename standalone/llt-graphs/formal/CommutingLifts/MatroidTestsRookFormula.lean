module
public import CommutingLifts.MatroidTestsWitness

/-!
# Exact mixed LLT polynomial for every completed transversal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Polynomial Cube Cube.Vertex PairsAt Collisions

namespace Groups.Completion

variable {s d n : ℕ} {A : Graphic s d} {x : Fin n → Edge s}
    (Z : Completion A x) (o : OrderCode s)

open Alternant

/-- Enumeration of fillings strictly decreasing on every ordered
two-box group. The extra isolated boxes carry arbitrary letters. -/
def downhill (s : ℕ) (I : Type*) [Fintype I] (m : ℕ) :=
  enumerate (fun w : Pieces s I → Fin m => if descents w = univ then (1 : ℤ[X]) else 0)

theorem difference_enum {V : Type*} [Fintype V] {m : ℕ}
    (f : Vertex n → (V → Fin m) → ℤ[X]) :
    difference (fun u => enumerate (f u)) = enumerate (fun w => difference (fun u => f u w)) := by
  unfold enumerate
  rw [difference_sum]
  refine sum_congr rfl fun w _ => ?_
  exact difference_map (MvPolynomial.monomial (expVec (freq w))).toAddMonoidHom (fun u => f u w)

/-- This identity is before Schur extraction. In symmetric function
notation the last factor is e₂ to the number of slots times p₁ to s+1. -/
theorem formula (m : ℕ) :
    Changes.mixed ((Z.layout o).tuple Z.toggle) o.symm A m =
      MvPolynomial.C ((X-1 : ℤ[X])^(n-height A x)) * downhill s Z.Slot m := by
  change difference (fun u => enumerate (fun w : Pieces s Z.Slot → Fin m =>
    A.weight (((Z.layout o).strip Z.toggle u).setting o) w)) = _
  rw [difference_enum, downhill, ← Flats.factor]
  refine congrArg enumerate (funext fun w => ?_)
  rw [Z.weighted]
  split <;> simp

end Groups.Completion

end MatroidTests

end
end CommutingLifts

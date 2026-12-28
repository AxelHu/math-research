module
public import CommutingLifts.CollisionsTriangle

/-!
# Four successive letters and two differences
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Equiv Finset
open scoped Classical

namespace Four

variable {I R V W : Type*} [LinearOrder I] [Fintype I] [CommRing R] [Fintype V] [Fintype W]
    {m n : ℕ} (x : I → R)


omit [Fintype I] in
theorem trail_weight (q : R) (i j k l : I) :
    weight q i j * weight q j k * weight q k l =
      1 + (q-1) * (inversion i j + inversion j k + inversion k l) +
      (q-1)^2 * (inversion i j * inversion j k + inversion j k * inversion k l +
        inversion i j * inversion k l) +
      (q-1)^3 * (inversion i j * inversion j k * inversion k l) := by
  simp only [weight_eq]
  ring

def trail (q : R) : R := tally x (fun u : Fin 4 → I =>
  weight q (u 0) (u 1) * weight q (u 1) (u 2) * weight q (u 2) (u 3))

theorem trail_formula (q : R) :
    trail x q = first x ^ 4 + 3*(q-1)*first x ^ 2 * second x +
      (q-1)^2 * (2*first x * third x + second x ^ 2) + (q-1)^3 * fourth x := by
  have ha :
      tally x (fun u : Fin 4 → I => inversion (u 0) (u 1) * inversion (u 1) (u 2)) =
        first x * third x := by
    rw [drop_last x (fun i j k => inversion i j * inversion j k),tally_third]
  have hb :
      tally x (fun u : Fin 4 → I => inversion (u 1) (u 2) * inversion (u 2) (u 3)) =
        first x * third x := by
    rw [← tally_third]
    exact drop_first x (fun u : Fin 3 → I => inversion (u 0) (u 1) * inversion (u 1) (u 2))
  unfold trail fourth
  simp only [trail_weight,tally_add,tally_mul,unweighted,ha,hb,join x inversion inversion,
    tally_second,single_four x (show (0 : Fin 4) ≠ 1 by decide),
    single_four x (show (1 : Fin 4) ≠ 2 by decide),
    single_four x (show (2 : Fin 4) ≠ 3 by decide)]
  ring

theorem cycle (q : R) :
    complete x q - 3 * path x q + 3 * first x * edge x q - first x ^ 3 =
      (q-1)^2 * (first x * second x - third x + (q-1)*third x) := by
  rw [complete_formula,path_formula,edge_formula]
  ring

theorem triangle_vs_trail (q : R) :
    first x * complete x q - trail x q =
      (q-1)^2 * ((first x ^ 2-second x) * second x + (q-1)*(first x * third x - fourth x)) := by
  rw [complete_formula,trail_formula]
  ring

end Four

end Collisions

end
end CommutingLifts

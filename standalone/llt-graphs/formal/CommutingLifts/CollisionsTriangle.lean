module
public import CommutingLifts.CollisionsTallyTerms
public import Mathlib.Tactic.Order

/-!
# Three comparisons and the triangle on any ordered alphabet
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


omit [LinearOrder I] in
theorem pair_reindex (w : I → I → R) {a b i j : V} (hab : a ≠ b) (hij : i ≠ j) :
    tally x (fun u : V → I => w (u a) (u b)) =
    tally x (fun u : V → I => w (u i) (u j)) := by
  let e := Equiv.swap a i
  have hn : i ≠ e b := (show e a = i from Equiv.swap_apply_left _ _).symm ▸
    e.injective.ne hab
  rw [reindex x (e.trans (Equiv.swap (e b) j))]
  have ha : e a = i := Equiv.swap_apply_left _ _
  simp only [Function.comp_apply,Equiv.trans_apply,ha,
    Equiv.swap_apply_of_ne_of_ne hn hij,Equiv.swap_apply_left]

theorem single_three {i j : Fin 3} (h : i ≠ j) :
    tally x (fun u : Fin 3 → I => inversion (u i) (u j)) =
      first x * second x := by
  rw [pair_reindex x inversion h (show (1 : Fin 3) ≠ 2 by decide),← tally_second]
  exact drop_first x (fun u : Fin 2 → I => inversion (u 0) (u 1))

theorem single_four {i j : Fin 4} (h : i ≠ j) :
    tally x (fun u : Fin 4 → I => inversion (u i) (u j)) =
      first x ^ 2 * second x := by
  rw [pair_reindex x inversion h (show (1 : Fin 4) ≠ 2 by decide),
    pow_two,mul_assoc,← single_three x (show (0 : Fin 3) ≠ 1 by decide)]
  exact drop_first x (fun u : Fin 3 → I => inversion (u 0) (u 1))

omit [Fintype I] in
/-- The identities rs = rst and rt + ts = t + rs hold even at ties,
with r, s the successive strict comparisons and t the outside one. -/
theorem complete_weight (q : R) (i j k : I) :
    weight q i j * weight q i k * weight q j k =
      1 + (q-1) * (inversion i j + inversion i k + inversion j k) +
      (q-1)^2 * (inversion i k + 2 * (inversion i j * inversion j k)) +
      (q-1)^3 * (inversion i j * inversion j k) := by
  unfold weight inversion
  split_ifs <;> first | order | ring

def complete (q : R) : R :=
  tally x (fun u : Fin 3 → I =>
    weight q (u 0) (u 1) * weight q (u 0) (u 2) * weight q (u 1) (u 2))

theorem complete_formula (q : R) :
    complete x q = first x ^ 3 + (q^2+q-2)*first x * second x +
      (q-1)^2*(q+1) * third x := by
  unfold complete
  simp only [complete_weight,tally_add,tally_mul,unweighted,tally_third,
    single_three x (show (0 : Fin 3) ≠ 1 by decide),
    single_three x (show (0 : Fin 3) ≠ 2 by decide),
    single_three x (show (1 : Fin 3) ≠ 2 by decide)]
  ring

end Four

end Collisions

end
end CommutingLifts

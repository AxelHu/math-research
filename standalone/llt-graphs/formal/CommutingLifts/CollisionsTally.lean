module
public import CommutingLifts.CollisionsFour
public import CommutingLifts.CumulantsBundle

/-!
# Universal ordered-letter sums for the small diagrams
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


def tally (w : (V → I) → R) := ∑ u, (∏ i, x (u i)) * w u

def plug (x : Fin n → R) {A : Type*} [CommRing A] (f : A →+* R) :=
  MvPolynomial.eval₂Hom f x

omit [LinearOrder I] in
theorem read_polynomial {A : Type*} [CommRing A] (f : A →+* R) (z : Fin n → R)
    (w : (V → Fin n) → A) :
    plug z f (enumerate w) = tally z (fun u => f (w u)) := by
  simp only [plug,enumerate,map_sum,as_powers,map_mul,map_prod,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C,tally]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem as_tally {A : Type*} [CommRing A] (w : (V → Fin n) → A) :
    enumerate w = tally MvPolynomial.X (fun u => MvPolynomial.C (w u)) := by
  simp only [enumerate,as_powers,tally]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [LinearOrder I] in
theorem reindex (e : V ≃ W) (w : (V → I) → R) :
    tally x w = tally x (fun u : W → I => w (u ∘ e)) := by
  symm
  apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl I))
  intro u
  change _ = (∏ i, x (u (e i))) * w (u ∘ e)
  rw [Equiv.prod_comp e (fun i => x (u i))]

omit [LinearOrder I] in
theorem cons (w : (Fin (m+1) → I) → R) :
    tally x w = ∑ i, x i * tally x (fun u : Fin m → I => w (Fin.cons i u)) := by
  unfold tally
  let e : I × (Fin m → I) ≃ (Fin (m+1) → I) := Fin.consEquiv (fun _ => I)
  rw [univ_eq _ (inferInstance : Fintype (Fin (m+1) → I))]
  refine (Equiv.sum_comp e (fun u => (∏ i, x (u i)) * w u)).symm.trans ?_
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr (univ_eq _ _)
  intro u _
  change (∏ j, x (Fin.cons (α := fun _ : Fin (m+1) => I) i u j)) * w (Fin.cons i u) = _
  rw [Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ,mul_assoc]

omit [LinearOrder I] in
theorem empty (w : (Fin 0 → I) → R) : tally x w = w default := by
  simp [tally]

omit [LinearOrder I] in
theorem two (w : I → I → R) :
    tally x (fun u : Fin 2 → I => w (u 0) (u 1)) =
      ∑ i, x i * ∑ j, x j * w i j := by
  simp only [cons,empty,Fin.cons_zero,Fin.cons_one]

omit [LinearOrder I] in
theorem three (w : I → I → I → R) :
    tally x (fun u : Fin 3 → I => w (u 0) (u 1) (u 2)) =
      ∑ i, x i * ∑ j, x j * ∑ k, x k * w i j k := by
  simp only [cons,empty]
  rfl

omit [LinearOrder I] in
theorem four (w : I → I → I → I → R) :
    tally x (fun u : Fin 4 → I => w (u 0) (u 1) (u 2) (u 3)) =
      ∑ i, x i * ∑ j, x j * ∑ k, x k * ∑ l, x l * w i j k l := by
  simp only [cons,empty]
  rfl

end Four

end Collisions

end
end CommutingLifts

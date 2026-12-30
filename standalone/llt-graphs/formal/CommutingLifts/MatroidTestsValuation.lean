module
public import CommutingLifts.MatroidTestsPowers

/-!
# The exact q-minus-one valuation on the binary witnesses
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Polynomial Cube Cube.Vertex PairsAt Collisions Alternant

namespace Groups.Completion

variable {s d n m k b : ℕ} {A : Graphic s d} {x : Fin n → Edge s}
    (Z : Completion A x) (o : OrderCode s)

def atOne : MvPolynomial (Fin 2) ℤ[X] →+* ℤ :=
  MvPolynomial.eval₂Hom (evalRingHom 1) (fun _ => 1)

theorem positive_one (s : ℕ) (I : Type*) [Fintype I] :
    0 < atOne (downhill s I 2) := by
  let _ : DecidableEq (Pieces s I) := Classical.typeDecidableEq _
  unfold downhill enumerate
  rw [map_sum]
  have hw : descents (decreasing s I) = univ := by
    apply eq_univ_of_forall
    exact fun _ => mem_filter.mpr ⟨mem_univ _,show (0 : Fin 2) < 1 by decide⟩
  refine sum_pos' (fun w _ => ?_) ⟨decreasing s I,mem_univ _,?_⟩
  · rw [atOne,MvPolynomial.eval₂Hom_monomial]
    dsimp only
    split <;> simp
  · simp [hw,atOne,MvPolynomial.eval₂Hom_monomial]

theorem lower (hp : AfterDivision b k (Changes.mixed ((Z.layout o).tuple Z.toggle)
    o.symm A 2)) : n-height A x ≤ k := by
  obtain ⟨H,hH,hp⟩ := hp
  by_contra! hn
  rw [Z.formula] at hH
  have he := reduce (d := k) (k := n-height A x-k)
    (F := H) (G := downhill s Z.Slot 2) (by rw [add_tsub_cancel_of_le hn.le,hH])
  rw [he] at hp
  have hz := hp.zero_of_factor (by
    rw [eval_pow,eval_sub,eval_X,eval_one,sub_self,zero_pow (by omega)])
  have hq := (mul_eq_zero.mp hz).resolve_left (power_ne _ _)
  exact (positive_one s Z.Slot).ne' (by rw [hq,map_zero])

theorem upper (hp : AfterDivision b k (Changes.mixed ((Z.layout o).tuple Z.toggle)
    o.symm A 2)) : k ≤ n-height A x := by
  obtain ⟨H,hH,_⟩ := hp
  by_contra! hn
  rw [Z.formula] at hH
  have he := reduce (d := n-height A x) (k := k-(n-height A x))
    (F := downhill s Z.Slot 2) (G := H) (by rw [add_tsub_cancel_of_le hn.le,hH])
  have hz := congrArg atOne he
  rw [map_mul,atOne,MvPolynomial.eval₂Hom_C] at hz
  have hq : evalRingHom (1 : ℤ) ((X-1)^(k-(n-height A x))) = 0 := by
    change eval (1 : ℤ) _ = 0
    rw [eval_pow,eval_sub,eval_X,eval_one,sub_self,zero_pow (by omega)]
  rw [hq,zero_mul] at hz
  exact (positive_one s Z.Slot).ne' hz

end Groups.Completion

end MatroidTests

end
end CommutingLifts

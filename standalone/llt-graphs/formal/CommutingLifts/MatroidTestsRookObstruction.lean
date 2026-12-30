module
public import CommutingLifts.MatroidTestsRookFormula

/-!
# Detection of every dependent transversal using only two letters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Polynomial Cube Cube.Vertex PairsAt Collisions Alternant

variable {s d n m : ℕ}

theorem zero_natural (p : ℕ[X]) (hp : eval (1 : ℤ) (p.map (Nat.castRingHom ℤ)) = 0) :
    p = 0 := by
  rw [eval_one_map] at hp
  have hz : p.eval 1 = 0 := by simpa using hp
  rw [eval_eq_sum, Polynomial.sum] at hz
  simp only [one_pow,mul_one] at hz
  by_contra h
  exact (sum_pos (fun i hi => Nat.pos_of_ne_zero (mem_support_iff.mp hi))
    (support_nonempty.mpr h)).ne' hz

/-- A nonzero Schur-positive enumeration cannot disappear at q=1. -/
theorem Positive.zero_of_factor {q : ℤ[X]} (hq : eval 1 q = 0)
    {Y : MvPolynomial (Fin m) ℤ[X]} (h : Positive n (MvPolynomial.C q * Y)) :
    MvPolynomial.C q * Y = 0 := by
  obtain ⟨p,hp,hf⟩ := h
  rw [hf]
  refine sum_eq_zero fun a ha => ?_
  have hz : eval 1 ((p a).map (Nat.castRingHom ℤ)) = 0 := by
    rw [← hp a (member.mp ha).1,Cumulative.scale,eval_mul,hq,zero_mul]
  rw [zero_natural _ hz,Polynomial.map_zero,map_zero,zero_mul]

namespace Groups.Completion

variable {A : Graphic s d} {x : Fin n → Edge s} (Z : Completion A x)
    (o : OrderCode s)

def decreasing (s : ℕ) (I : Type*) : Pieces s I → Fin 2 :=
  Sum.elim (fun _ => 0) (fun v => if v.2 then 0 else 1)

theorem positive_binary (s : ℕ) (I : Type*) [Fintype I] :
    0 < binary 1 1 (downhill s I 2) := by
  let _ : DecidableEq (Pieces s I) := Classical.typeDecidableEq _
  unfold downhill enumerate
  rw [map_sum]
  have ht (w : Pieces s I → Fin 2) : word 1 1 w = 1 := by
    apply prod_eq_one
    intro i _
    generalize w i = j
    fin_cases j <;> rfl
  have hw : descents (decreasing s I) = univ := by
    apply eq_univ_of_forall
    exact fun _ => mem_filter.mpr ⟨mem_univ _,show (0 : Fin 2) < 1 by decide⟩
  refine sum_pos' (fun w _ => ?_) ⟨decreasing s I,mem_univ _,?_⟩
  · rw [binary_monomial,ht,one_mul]
    dsimp only
    split <;> simp
  · rw [binary_monomial,ht,one_mul]
    simp [hw]

theorem negative (h : height A x < n) (b : ℕ) :
    ¬Positive b (Changes.mixed ((Z.layout o).tuple Z.toggle) o.symm A 2) := by
  rw [Z.formula]
  intro hp
  have hz := hp.zero_of_factor (by
    rw [eval_pow,eval_sub,eval_X,eval_one,sub_self,zero_pow (by omega)])
  have hb := congrArg (binary 1 1) hz
  rw [map_mul,map_zero] at hb
  have hq : binary 1 1 (MvPolynomial.C ((X-1 : ℤ[X])^(n-height A x))) = 1 := by
    rw [binary,MvPolynomial.eval₂Hom_C]
    change eval 2 _ = _
    norm_num
  rw [hq,one_mul] at hb
  exact (positive_binary _ _).ne' hb

end Groups.Completion

end MatroidTests

end
end CommutingLifts

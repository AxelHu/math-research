module

public import PricePolar.Differences

/-! Testing ordinary biadditive phases by degree two and degree three. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] {d : ℕ}


theorem step_add (x y : G) :
    step ℤ (x+y) = step ℤ x + step ℤ y + step ℤ x * step ℤ y := by
  simp only [step,pt_sum]
  ring

theorem degree_of_base {f : G → A}
    (h : ∀ x : Fin (d+1) → G, eval f (∏ i, step ℤ (x i)) = 0) :
    DegreeLT (d+1) f := by
  apply (degree_iff f).mpr
  intro x hx
  refine power_ind d (P := fun t => eval f t = 0) ?_ ?_ h hx
  · intro a b ha hb
    rw [map_add,ha,hb,add_zero]
  · intro c a ha
    rw [map_smul,ha,smul_zero]

theorem zero_degree (d : ℕ) : DegreeLT d (0 : G → A) := by
  have h : eval (0 : G → A) = 0 := eval_ext (fun _ => rfl)
  intro a v
  rw [h]
  rfl

def diag (B : G →+ G →+ A) (x : G) := B x x

theorem eval_diag (B : G →+ G →+ A) (x y : G) :
    eval (diag B) (step ℤ x * step ℤ y) = B x y + B y x := by
  simp only [eval_pair,diag,map_add,AddMonoidHom.add_apply,map_zero]
  abel

theorem eval_diag_three (B : G →+ G →+ A) (x y z : G) :
    eval (diag B) (step ℤ x * step ℤ y * step ℤ z) = 0 := by
  have he := eval_diag B (x+y) z
  rw [step_add,add_mul,add_mul,map_add,map_add,eval_diag,eval_diag,
    map_add,AddMonoidHom.add_apply,map_add] at he
  apply add_left_cancel (a := (B x z + B z x) + (B y z + B z y))
  rw [he]
  abel

theorem degree_diag (B : G →+ G →+ A) : DegreeLT 3 (diag B) := by
  apply degree_of_base (d := 2)
  intro x
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one,
    ← mul_assoc,eval_diag_three]

theorem additive_of_degree {f : G → A} (hf : DegreeLT 2 f) :
    ∃ b : G →+ A, ∀ x, f x = b x + f 0 := by
  let b : G →+ A := AddMonoidHom.mk' (fun x => f x - f 0) (by
    intro x y
    have he := degree_of_table (n := 1) hf (step ℤ x * step ℤ y)
      (by rw [pow_two]; exact Ideal.mul_mem_mul (step_mem x) (step_mem y))
    rw [eval_pair,← neg_eq_iff_add_eq_zero] at he
    have hh : f (x+y) = -f 0 + f x + f y := by
      rw [← he]
      abel
    rw [hh]
    abel)
  exact ⟨b,fun x => (sub_add_cancel (f x) (f 0)).symm⟩

def pairAlong (B : G →+ G →+ A) (u v : G →+ G) : G →+ G →+ A :=
  AddMonoidHom.mk' (fun x => (B (u x)).comp v) (by
    intro x y
    ext z
    simp)

theorem pairAlong_apply (B : G →+ G →+ A) (u v : G →+ G) (x y : G) :
    pairAlong B u v x y = B (u x) (v y) := rfl

end PhasePrices.Polar

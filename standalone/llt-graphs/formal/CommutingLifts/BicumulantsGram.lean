module
public import CommutingLifts.BicumulantsInitial
public import CommutingLifts.BicumulantsFactorial

/-!
# Convolution coordinates and the integer evaluation grid
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix

namespace Convolution
variable {B K : Type*} [Fintype B] [Field K]

def op (c : Perm B → K) : Matrix (Perm B) (Perm B) K :=
  .of fun σ τ => c (τ * σ⁻¹)

def id (B K : Type*) [Field K] (σ : Perm B) : K := if σ = 1 then 1 else 0

theorem id_apply : op (id B K) = 1 := by
  ext σ τ
  simp [Matrix.one_apply,op,id,mul_inv_eq_one,eq_comm]

omit [Fintype B] in
theorem sub (a b : Perm B → K) : op (a-b) = op a - op b := rfl

def filtered (c : Perm B → K) : Filtered B (Fin (op c).rank) K where
  c := c
  left := (Square.factor (op c)).choose
  right := (Square.factor (op c)).choose_spec.choose
  kernel σ τ := congrArg (fun A : Matrix (Perm B) (Perm B) K => A σ τ)
    (Square.factor (op c)).choose_spec.choose_spec

end Convolution

namespace Packed
open Convolution
variable {B G K I J : Type*} [Fintype B] [Field K]
  (D : Packed B G) (c : Perm B → K)

/-- The convolution on the second argument, in the top coefficient pairing. -/
def entry (u v : Word B G) : K :=
  ∑ g, c g * (D.blank.top u (v.act g) : K)

def gram (u : I → Word B G) (v : J → Word B G) : Matrix I J K :=
  .of fun i j => D.entry c (u i) (v j)

theorem unit (u v : Word B G) :
    D.entry (Convolution.id B K) u v = (D.blank.top u v : K) := by
  rw [entry,Finset.sum_eq_single_of_mem 1 (mem_univ _)]
  · simp only [Convolution.id,ite_true,one_mul]
    rfl
  · intro g _ hg
    rw [Convolution.id,ite_eq_right hg,zero_mul]

theorem subtract (a b : Perm B → K) (u : I → Word B G) (v : J → Word B G) :
    D.gram (a-b) u v = D.gram a u v - D.gram b u v := by
  ext i j
  simp only [gram,of_apply,Matrix.sub_apply,entry,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem zero {u v : Word B G} (h : total u.wt + total v.wt ≠ D.blank.vol) :
    D.entry c u v = 0 := by
  apply sum_eq_zero
  intro g _
  rw [D.blank.top_zero _ _ (by rwa [Word.wt_act]),Int.cast_zero,mul_zero]

/-- Evaluate at the integral grid in the ground field. This gives an upper
bound for the rank of any convolution in the top form. -/
def grid (K : Type*) [Field K] : Board B G K := ⟨D,fun _ i => i,fun _ j => j⟩

theorem nonzero_grid [CharZero K] : (D.grid K).denom ≠ 0 := by
  have aux (m) : Newton.basis (fun i => (i : K)) m m ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ hi => sub_ne_zero.mpr
      (Nat.cast_injective.ne (mem_range.mp hi).ne')
  exact prod_ne_zero_iff.mpr fun _ _ => mul_ne_zero (aux _) (aux _)

end Packed

end Bicumulants

end
end CommutingLifts

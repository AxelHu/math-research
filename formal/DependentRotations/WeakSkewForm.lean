import DependentRotations.WeakRankRise

/-!
# The invariant trace form and the adjoint action
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

def adj : Op →ₗ[ℝ] Op →ₗ[ℝ] Op where
  toFun X := {
    toFun := fun Y => X*Y-Y*X
    map_add' := by intro Y Z; rw [mul_add,add_mul,add_sub_add_comm]
    map_smul' := by intro t Y; rw [mul_smul_comm,smul_mul_assoc,← smul_sub]; rfl }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro Z
    change (X+Y)*Z-Z*(X+Y) = (X*Z-Z*X)+(Y*Z-Z*Y)
    rw [add_mul,mul_add,add_sub_add_comm]
  map_smul' := by
    intro t X
    apply LinearMap.ext
    intro Y
    change (t • X)*Y-Y*(t • X) = t • (X*Y-Y*X)
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]

def form : Op →ₗ[ℝ] Op →ₗ[ℝ] ℝ where
  toFun X := {
    toFun := fun Y => -opTrace (X*Y)
    map_add' := by intro Y Z; rw [mul_add,map_add,neg_add]
    map_smul' := by intro t Y; rw [mul_smul_comm,map_smul,smul_neg]; rfl }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro Z
    change -opTrace ((X+Y)*Z) = -opTrace (X*Z) + -opTrace (Y*Z)
    rw [add_mul,map_add,neg_add]
  map_smul' := by
    intro t X
    apply LinearMap.ext
    intro Y
    change -opTrace ((t • X)*Y) = t • -opTrace (X*Y)
    rw [smul_mul_assoc,map_smul,smul_neg]

theorem adj_apply (X Y : Op) : adj X Y = X*Y-Y*X := rfl

theorem adj_swap (X Y : Op) : adj X Y = - adj Y X := (neg_sub _ _).symm

theorem jacobi (X Y Z : Op) : adj X (adj Y Z) = adj (adj X Y) Z + adj Y (adj X Z) := by
  simp only [adj_apply]
  noncomm_ring

theorem form_apply (X Y : Op) : form X Y = -opTrace (X*Y) := rfl

theorem form_comm (X Y : Op) : form X Y = form Y X := congrArg Neg.neg (opTrace_comm X Y)

theorem form_adj (X Y Z : Op) : form (adj X Y) Z = form X (adj Y Z) :=
  congrArg Neg.neg (opTrace_bracket X Y Z)

theorem form_move (X Y Z : Op) : form (adj X Y) Z = -form Y (adj X Z) := by
  rw [adj_swap,map_neg,LinearMap.neg_apply,form_adj]

theorem form_tangent (X Y : Op) : form Y (adj X Y) = 0 := by
  linarith [form_move X Y Y, form_comm Y (adj X Y)]

end DependentRotations.Mixing.Single

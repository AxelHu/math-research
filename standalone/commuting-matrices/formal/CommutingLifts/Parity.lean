module
public import CommutingLifts.Alternating
public import CommutingLifts.IntegralTrace
public import CommutingLifts.Dual
public import CommutingLifts.Tangent

/-!
# Tangent parity in residue characteristic two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix Module

variable {K I : Type*} [Field K] [CharP K 2] [Fintype I]

lemma comm_eq (X Y : Matrix I I K) : commutator X Y = X*Y + Y*X := by
  rw [commutator,sub_eq_add_neg,neg_eq_iff_add_eq_zero.mpr (matrix_twice (Y * X))]

lemma deriv_eq (T V : Triple I K) : deriv T V = tangent T V := by
  simp only [deriv,tangent,cross,comm_eq,delta,add_assoc]

lemma alternating (T V : Triple I K) : pair (tangent T V) V = 0 := by
  rw [pair_flip,← deriv_eq,hessian_self,CharTwo.two_eq_zero,zero_mul]

def pairing : Triple I K →ₗ[K] Triple I K →ₗ[K] K where
  toFun V :=
    { toFun := fun W => pair V W
      map_add' := by
        intro X Y
        simp only [pair,Prod.fst_add,Prod.snd_add,Matrix.mul_add,trace_add]
        ac_rfl
      map_smul' := by
        intro a X
        simp [pair,mul_add] }
  map_add' X Y := by
    apply LinearMap.ext
    intro Z
    change pair (X+Y) Z = pair X Z + pair Y Z
    simp only [pair,Prod.fst_add,Prod.snd_add,
      Matrix.add_mul,trace_add]
    ac_rfl
  map_smul' a X := by
    apply LinearMap.ext
    intro Z
    change pair (a • X) Z = a * pair X Z
    simp [pair,mul_add]

def hessian (T : Triple I K) := pairing.comp (linearPart T)

omit [CharP K 2] in
lemma ker_hessian (T : Triple I K) : (hessian T).ker = (linearPart T).ker := by
  classical
  ext V
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    apply pair_right
    intro Z
    rw [pair_flip]
    exact LinearMap.congr_fun h Z
  · intro h
    apply LinearMap.ext
    intro Z
    change pair (linearPart T V) Z = 0
    rw [h,pair_flip,pair_zero]

/-- No commutation or grading assumption is needed for the even rank. -/
theorem even_deriv (T : Triple I K) : Even (finrank K (linearPart T).range) := by
  classical
  have he := even_rank (hessian T) (alternating T)
  have hf := (hessian T).finrank_range_add_finrank_ker
  rw [ker_hessian] at hf
  have hr := Nat.add_right_cancel (hf.trans (linearPart T).finrank_range_add_finrank_ker.symm)
  rwa [hr] at he

/-- The framed tangent dimension, after removing the infinitesimal
change of basis. Here m is the number of framing vectors. -/
theorem framed_parity (T : Triple I K) (m : ℕ) :
    (finrank K (linearPart T).ker + m * Fintype.card I + Fintype.card I ^ 2) % 2 =
      (m * Fintype.card I) % 2 := by
  classical
  have hf := (linearPart T).finrank_range_add_finrank_ker
  have hd : finrank K (Triple I K) = 3 * Fintype.card I ^ 2 := by
    simp only [Triple,finrank_prod,finrank_matrix,finrank_self,mul_one]
    ring
  rw [hd] at hf
  obtain ⟨r,hr⟩ := even_deriv T
  omega

end Jets

end
end CommutingLifts

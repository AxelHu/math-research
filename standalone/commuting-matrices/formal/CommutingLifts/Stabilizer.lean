module
public import CommutingLifts.Ratio
public import CommutingLifts.Dual

/-!
# Trace duality for the coadjoint stabilizer
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Multiplier

open Tensor
variable [CharP K 2]

def ad (T : Matrix I I K) : Matrix I I K →ₗ[K] Matrix I I K where
  toFun := bracket T
  map_add' D E := by rw [bracket,Matrix.mul_add,Matrix.add_mul,add_add_add_comm]; rfl
  map_smul' a D := by rw [bracket,Matrix.mul_smul,Matrix.smul_mul,← smul_add]; rfl

omit [LinearOrder I] [CharP K 2] in
lemma ad_pair (T D C : Matrix I I K) :
    trace (bracket T D * C) = trace (D * bracket T C) := by
  rw [bracket,bracket,Matrix.add_mul,Matrix.mul_add,trace_add,trace_add,
      trace_mul_cycle T D C,mul_assoc D T C,trace_mul_comm (C*T),add_comm]

theorem solvable {T B : Matrix I I K} :
    (∃ D, bracket T D = B) ↔ ∀ C, Commute T C → trace (B*C) = 0 := by
  constructor
  · rintro ⟨D,rfl⟩ C hc
    rw [ad_pair,bracket,hc.eq,matrix_twice,Matrix.mul_zero,trace_zero]
  · intro h
    change ∃ D, ad T D = B
    rw [← LinearMap.mem_range]
    by_contra hb
    obtain ⟨f,hf,hle⟩ := Submodule.exists_le_ker_of_notMem hb
    obtain ⟨C,hC⟩ := rep_matrix f
    have hz : bracket T C = 0 := by
      have hv : ∀ D, trace (D * bracket T C) = 0 := by
        intro D
        rw [← ad_pair,← hC]
        exact LinearMap.mem_ker.mp (hle (LinearMap.mem_range.mpr ⟨D,rfl⟩))
      ext i j
      simpa [trace_single_mul] using hv (single j i 1)
    exact hf ((hC B).trans (h C (Network.of_bracket hz)))

/-- A stabilizer condition for the coadjoint functional induced by X. -/
theorem stabilizes (T X : Matrix I I K) (G : (Matrix I I K)ˣ) :
    (∃ D, bracket T D = move G X) ↔
    ∀ C, Commute T C → trace (X * act G⁻¹ C) = trace (X * C) := by
  rw [solvable]
  refine forall_congr' fun C => forall_congr' fun _ => ?_
  rw [move,Matrix.add_mul,trace_add,CharTwo.add_eq_zero,act,act,inv_inv]
  rw [← mul_assoc,← mul_assoc,trace_mul_cycle (X*G.val) C (G⁻¹).val,← mul_assoc]

end Multiplier

end
end CommutingLifts

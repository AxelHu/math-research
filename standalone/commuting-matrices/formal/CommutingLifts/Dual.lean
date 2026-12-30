module
public import CommutingLifts.Families
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Separation by the trace pairing
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

lemma rep_matrix (f : Matrix I I K →ₗ[K] K) :
    ∃ A : Matrix I I K, ∀ M, f M = trace (M * A) := by
  refine ⟨Matrix.of (fun i j => f (single j i 1)), fun M => ?_⟩
  rw [matrix_eq_sum_single M]
  simp only [map_sum,Matrix.sum_mul,trace_sum,trace_single_mul,of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul,smul_single,smul_eq_mul,mul_one]

theorem rep_triple (f : Triple I K →ₗ[K] K) : ∃ Z, ∀ X, f X = pair X Z := by
  let i : Matrix I I K →ₗ[K] Triple I K := LinearMap.inl _ _ _
  let j : Matrix I I K →ₗ[K] Triple I K :=
    (LinearMap.inr _ _ _).comp (LinearMap.inl _ _ _)
  let k : Matrix I I K →ₗ[K] Triple I K :=
    (LinearMap.inr _ _ _).comp (LinearMap.inr _ _ _)
  obtain ⟨A,hA⟩ := rep_matrix (f.comp i)
  obtain ⟨B,hB⟩ := rep_matrix (f.comp j)
  obtain ⟨C,hC⟩ := rep_matrix (f.comp k)
  refine ⟨(A,B,C), fun ⟨X,Y,Z⟩ => ?_⟩
  have h : (X,Y,Z) = i X + j Y + k Z := by
    simp [i,j,k,Prod.mk_add_mk]
  change f (X,Y,Z) = trace (X * A) + trace (Y * B) + trace (Z * C)
  rw [h,map_add,map_add,← hA,← hB,← hC]
  rfl

theorem pair_right {Z : Triple I K} (h : ∀ X, pair X Z = 0) : Z = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i j
    simpa [pair,trace_single_mul] using h (single j i 1,0,0)
  · ext i j
    simpa [pair,trace_single_mul] using h (0,single j i 1,0)
  · ext i j
    simpa [pair,trace_single_mul] using h (0,0,single j i 1)

/-- The criterion does not require the linear operator to be invertible. -/
theorem solve_symmetric (D : Triple I K →ₗ[K] Triple I K)
    (hs : ∀ X Z, pair (D X) Z = pair X (D Z))
    (B : Triple I K) (h : ∀ Z, D Z = 0 → pair B Z = 0) :
    ∃ Y, D Y = B := by
  rw [← LinearMap.mem_range]
  by_contra hb
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hb
  obtain ⟨Z,hZ⟩ := rep_triple f
  have hz : D Z = 0 := by
    apply pair_right
    intro X
    rw [← hs,← hZ]
    exact LinearMap.mem_ker.mp (hker (LinearMap.mem_range.mpr ⟨X,rfl⟩))
  exact hf ((hZ B).trans (h Z hz))

end
end CommutingLifts

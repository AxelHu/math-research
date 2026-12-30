module
public import CommutingLifts.Incidence
public import CommutingLifts.Dual

/-!
# Trace separation for edge constraints
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix Tensor

namespace Network

variable {E V I K : Type*} [Field K] [Fintype I]

variable [Fintype E] [DecidableEq I]

lemma rep_family (f : (E → Matrix I I K) →ₗ[K] K) :
    ∃ Z : E → Matrix I I K, ∀ X, f X = ∑ i, trace (X i * Z i) := by
  classical
  let inj := LinearMap.single K (fun _ : E => Matrix I I K)
  choose Z hZ using fun i => rep_matrix (f.comp (inj i))
  refine ⟨Z,fun X => ?_⟩
  have hx : ∑ i, inj i (X i) = X := by
    funext j
    simp [inj,Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← hx,map_sum]
  exact Finset.sum_congr rfl fun i _ => hZ i (X i)

lemma family_nondegenerate {D : E → Matrix I I K}
    (h : ∀ X : E → Matrix I I K, ∑ i, trace (X i * D i) = 0) : ∀ i, D i = 0 := by
  classical
  intro i
  ext p q
  have hh := h (fun j => if i = j then single q p 1 else 0)
  simpa [ite_mul,apply_ite trace,trace_single_mul] using hh

variable [Fintype V] [DecidableEq V]

/-- It suffices to evaluate a defect on balanced edge assignments. -/
theorem solve (s t : E → V) (A : V → Matrix I I K) (B : E → Matrix I I K)
    (h : ∀ Z, (∀ v, balance s t A Z v = 0) → ∑ i, trace (B i * Z i) = 0) :
    ∃ Y, derivative s t A Y = B := by
  rw [← LinearMap.mem_range]
  by_contra hn
  obtain ⟨f,hf,hle⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨Z,hZ⟩ := rep_family f
  refine hf ((hZ B).trans (h Z (family_nondegenerate ?_)))
  intro Y
  rw [← adjoint,← hZ]
  exact LinearMap.mem_ker.mp (hle (LinearMap.mem_range.mpr ⟨Y,rfl⟩))

end Network

end
end CommutingLifts

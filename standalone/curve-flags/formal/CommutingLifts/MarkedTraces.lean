module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Matrix.Basic

/-!
# Branch characters occur among trace forms from a flag
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

open Matrix Module

namespace Marked

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}

theorem strict_power {M : Matrix (Fin n) (Fin n) K}
    (strict : ∀ i j, j ≤ i → M i j = 0) : M^n = 0 := by
  have vanish (k : ℕ) (i j : Fin n) (h : j.val < i.val + k) :
      (M^k) i j = 0 := by
    induction k generalizing i j with
    | zero =>
      rw [pow_zero, Matrix.one_apply, ite_eq_right]
      rintro rfl
      omega
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : j ≤ r
      · rw [strict _ _ hr, mul_zero]
      · rw [ih i r (by omega), zero_mul]
  ext i j
  exact vanish n i j (by omega)

abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K

def traces (P : Submodule K (Mat n K)) (B : A →ₐ[K] Mat n K) :
    P →ₗ[K] Dual K A where
  toFun U :=
    { toFun := fun x => Matrix.trace (U.val * B x)
      map_add' := by intros; rw [map_add, mul_add, trace_add]
      map_smul' := by
        intro c x
        rw [map_smul, mul_smul_comm, trace_smul]
        rfl }
  map_add' := by
    intro U V
    ext x
    change Matrix.trace ((U.val + V.val) * B x) = _
    rw [add_mul, trace_add]
    rfl
  map_smul' := by
    intro c U
    ext x
    change Matrix.trace ((c • U.val) * B x) = _
    rw [smul_mul_assoc, trace_smul]
    rfl

/-- This uses only faithfulness of the representation. For multiplication
on a product of truncated branches each constant coordinate is such a
character. A basis of a refinement puts the required units in P. -/
theorem character_trace [FiniteDimensional K A] (B : A →ₐ[K] Mat n K)
    (faithful : Function.Injective B) (χ : A →ₐ[K] K) (P : Submodule K (Mat n K))
    (preserves : ∀ i j : Fin n, i ≤ j → single i j (1 : K) ∈ P) :
    ∃ U ∈ P, ∀ x, Matrix.trace (U * B x) = χ x := by
  let W := LinearMap.range (traces P B)
  have hm : χ.toLinearMap ∈ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)]
    refine (Submodule.mem_dualAnnihilator _).mpr fun x hx => ?_
    have strict (i j : Fin n) (h : j ≤ i) : B x i j = 0 := by
      let U : P := ⟨single j i 1, preserves _ _ h⟩
      have he := (Submodule.mem_dualCoannihilator x).mp hx _ ⟨U, rfl⟩
      change Matrix.trace (single j i (1 : K) * B x) = 0 at he
      simpa only [trace_single_mul, one_smul] using he
    have nil : x^n = 0 := faithful (by rw [map_pow, strict_power strict, map_zero])
    change χ x = 0
    exact eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow, nil, map_zero])
  obtain ⟨U, hU⟩ := hm
  exact ⟨U.val, U.property, fun x => LinearMap.congr_fun hU x⟩

end Marked

end Shift

end
end CommutingLifts

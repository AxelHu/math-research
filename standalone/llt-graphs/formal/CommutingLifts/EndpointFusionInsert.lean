module
public import CommutingLifts.EndpointFusionRank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The sequence of exterior powers at a distinguished final basis vector
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Insert

open ExteriorAlgebra Module

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

/-- Inserting the last vector on the left differs from insertion
on the right by a fixed sign. -/
def push (k : ℕ) (s : U →ₗ[K] V) (v : V) :
    (⋀[K]^k U) →ₗ[K] (⋀[K]^(k+1) V) where
  toFun x := ⟨ι K v * (exteriorPower.map k s x).val, by
    rw [ExteriorAlgebra.exteriorPower, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (exteriorPower.map k s x).property⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add, mul_add]
  map_smul' c x := by
    apply Subtype.ext
    simp only [map_smul, Submodule.coe_smul_of_tower, RingHom.id_apply, mul_smul_comm]

theorem push_coe {k : ℕ} (s : U →ₗ[K] V) (v : V) (x : ⋀[K]^k U) :
    (push k s v x).val = ι K v * ExteriorAlgebra.map s x.val := by
  rw [← exteriorPower.coe_map]; rfl

/-- Project after contracting. The unwanted term contains the vector
lost by the projection. -/
theorem recovery (p : V →ₗ[K] U) (v : V) (d : Dual K V) (hp : p v = 0)
    (hd : d v = 1) (x : ExteriorAlgebra K V) :
    ExteriorAlgebra.map p (CliffordAlgebra.contractLeft (Q := 0) d (ι K v * x)) =
      ExteriorAlgebra.map p x := by
  change ExteriorAlgebra.map p
    (CliffordAlgebra.contractLeft d (CliffordAlgebra.ι 0 v * x)) = _
  rw [CliffordAlgebra.contractLeft_ι_mul, hd, one_smul]
  change ExteriorAlgebra.map p
    (x - ι K v * CliffordAlgebra.contractLeft (Q := 0) d x) = _
  rw [map_sub, map_mul, map_apply_ι, hp, map_zero, zero_mul, sub_zero]

theorem injective (k : ℕ) (p : V →ₗ[K] U) (s : U →ₗ[K] V) (v : V)
    (d : Dual K V) (hs : p.comp s = .id) (hp : p v = 0) (hd : d v = 1) :
    Function.Injective (push k s v) := by
  intro x y h
  have he := congrArg Subtype.val h
  rw [push_coe, push_coe] at he
  have h₁ := recovery p v d hp hd (ExteriorAlgebra.map s x.val)
  rw [he, recovery p v d hp hd] at h₁
  have h₂ : (ExteriorAlgebra.map p).comp (ExteriorAlgebra.map s) = AlgHom.id K _ := by
    rw [map_comp_map, hs, ExteriorAlgebra.map_id]
  exact Subtype.ext (show y.val = x.val by
    simpa only [← AlgHom.comp_apply, h₂, AlgHom.id_apply] using h₁).symm

theorem exact [FiniteDimensional K U] [FiniteDimensional K V]
    (k : ℕ) (p : V →ₗ[K] U) (s : U →ₗ[K] V) (v : V) (d : Dual K V)
    (hs : p.comp s = .id) (hp : p v = 0) (hd : d v = 1)
    (hsize : finrank K V = finrank K U + 1) :
    LinearMap.range (push k s v) = LinearMap.ker (exteriorPower.map (k+1) p) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [exteriorPower.coe_map, push_coe, map_mul, map_apply_ι, hp, map_zero, zero_mul]
    rfl
  · have hsurj : Function.Surjective p := fun y => ⟨s y, DFunLike.congr_fun hs y⟩
    have h₁ := (exteriorPower.map (k+1) p).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (exteriorPower.map_surjective hsurj),
      finrank_top, exteriorPower.finrank_eq, exteriorPower.finrank_eq,
      hsize, Nat.choose_succ_succ] at h₁
    rw [LinearMap.finrank_range_of_inj (injective k p s v d hs hp hd), exteriorPower.finrank_eq]
    simp only [Nat.succ_eq_add_one] at h₁
    omega

end Insert

end EndpointFusion

end
end CommutingLifts

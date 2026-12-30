module
public import CommutingLifts.CumulantsTransverse
public import CommutingLifts.CumulantsFinite
public import CommutingLifts.CumulantsFrobenius
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Integral lattices in the actual graded cokernels
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System
open Chains Coordinate MvPolynomial
open scoped Classical

variable {s : ℕ} {I K : Type*} [LinearOrder I] [Fintype I] [CommRing K] [IsDomain K]
    (F : System K s I)

/-- The constant parameter is regular on every coordinate section. -/
theorem constant_regular {a : K} (ha : a ≠ 0) :
    (flag F.diagram.complex).Transverse (C a) := by
  intro k _ n v hv b
  have hb := hv b
  change specialize k ((C a • v) b) = 0 at hb
  change specialize k (v b) = 0
  have h0 : (C a : Pol K s) ≠ 0 := (map_ne_zero_iff _ (C_injective _ _)).mpr ha
  have he : specialize k (C a : Pol K s) = C a := by simp [specialize]
  rw [Pi.smul_apply, smul_eq_mul, map_mul, he] at hb
  exact (mul_eq_zero.mp hb).resolve_left h0

/-- Saturation of the penultimate boundary, without any base change. -/
theorem saturated {a : K} (ha : a ≠ 0)
    (v : F.diagram.Vec (s+1)) (u : F.diagram.Vec s) (h : a • v = F.diagram.boundary s u) :
    ∃ z, v = F.diagram.boundary s z := by
  have hv : (C a : Pol K s) • v = F.diagram.boundary s u := by
    rw [← h]
    funext b
    exact (MvPolynomial.smul_eq_C_mul (v b) a).symm
  apply (flag F.diagram.complex).saturated (F.constant_regular ha) _ v u hv
  intro k hk
  simpa only [flag,coords,dite_eq_left hk] using F.nilpotent ⟨k,hk⟩

variable (w : Part s → I → ℕ) (d : ℕ)

theorem torsion_free (h : F.Graded w) : Module.IsTorsionFree K (F.Top w d) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro a y hy
  by_cases ha : a = 0
  · exact .inl ha
  right
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨u,hu⟩ := hy
  have he : a • F.push w d (s+1) v = F.diagram.boundary s (F.push w d s u) := by
    rw [F.lifts w d h,hu,map_smul]
  obtain ⟨z,hz⟩ := F.saturated ha _ _ he
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨F.pull w d s z, by rw [← F.descends w d h,← hz,F.recover]⟩

attribute [local instance] ChainWeight.partType ChainWeight.cellType

theorem lattice [IsPrincipalIdealRing K] (h : F.Graded w) :
    Module.Finite K (F.Top w d) ∧ Module.Free K (F.Top w d) := by
  let := F.torsion_free w d h
  exact ⟨inferInstance, Module.free_of_finite_type_torsion_free'⟩

end Restrictions.System


namespace Grid.Setting
open Restrictions Stock
open scoped Classical
variable {V C T L : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s)

/-- The actual integral cohomology is finite free in every degree
and has bounded support. This also applies to repeated letters. -/
theorem integral (A : Stock V L) :
    (∀ d, Module.Finite ℤ (D.H A ℤ d) ∧ Module.Free ℤ (D.H A ℤ d)) ∧
      ∃ N : ℕ, ∀ d, N < d → Subsingleton (D.H A ℤ d) :=
  ⟨fun d => (D.F A ℤ).lattice _ d (g.grade A D.c D.b D.ok),
    (D.F A ℤ).finite_support _ (g.grade A D.c D.b D.ok)⟩

/-- The action on this lattice is defined over the integers before
any transfer to a field. -/
theorem integral_representation :
    ∃ ρ : ∀ d, Equiv.Perm V →* Module.End ℤ (D.RSpace d ℤ),
      (∀ d, ρ d = D.rep d ℤ) ∧
      (∀ d, Module.Finite ℤ (D.RSpace d ℤ) ∧ Module.Free ℤ (D.RSpace d ℤ)) ∧
      ∃ N : ℕ, ∀ d, N < d → Subsingleton (D.RSpace d ℤ) :=
  ⟨fun d => D.rep d ℤ,fun _ => rfl,D.integral (standard V)⟩

end Grid.Setting

end Cumulants

end
end CommutingLifts

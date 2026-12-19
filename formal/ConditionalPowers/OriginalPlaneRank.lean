import ConditionalPowers.Ranks
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalPlaneRank
variable {X Y V:Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  [FiniteDimensional ℝ V]
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] in
theorem range_restrict (R:X→ₗ[ℝ]Y) (B:Y→ₗ[ℝ]V):
    (R.domRestrict (B.comp R).ker).range=R.range ⊓ B.ker := by
  ext y;constructor
  · rintro ⟨⟨x,hx⟩,rfl⟩;exact ⟨⟨x,rfl⟩,hx⟩
  · rintro ⟨⟨x,rfl⟩,h⟩;exact ⟨⟨x,h⟩,rfl⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] in
/-- In an ordinary Grassmann chart the derivative on the transverse
kernel has rank r-k, not just a generic lower bound. This is the
rank identity in the parameter-tube calculation of Section 6. -/
theorem transverse (R:X→ₗ[ℝ]Y) (B:Y→ₗ[ℝ]V) (hs:Surjective (B.comp R)):
    Module.finrank ℝ (R.domRestrict (B.comp R).ker).range+Module.finrank ℝ V=Module.finrank ℝ R.range:=by
  let D:=B.domRestrict R.range
  have hd:Surjective D:=by intro v;obtain ⟨x,hx⟩:=hs v;exact ⟨⟨R x,⟨x,rfl⟩⟩,hx⟩
  let e:D.ker≃ₗ[ℝ](R.range ⊓ B.ker:Submodule ℝ Y):={
    toFun:=fun x=>⟨x.val.val,x.val.property,x.property⟩
    invFun:=fun y=>⟨⟨y.val,y.property.1⟩,y.property.2⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
  have h:=D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hd,finrank_top] at h
  rw [range_restrict,←e.finrank_eq,add_comm];exact h
#print axioms transverse
end ConditionalPowers.OriginalPlaneRank

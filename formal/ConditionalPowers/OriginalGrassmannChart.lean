import ConditionalPowers.OriginalPlaneFunctional
import Mathlib.Tactic
noncomputable section
open Function
namespace ConditionalPowers.OriginalGrassmannChart
variable {X W V Y:Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ W]
/-- In a chart with observation head + a ∘ tail, tail loses no further
rank on the intersection of the source image with the observation kernel.
The coordinate condition is joint injectivity, not separate injectivity. -/
theorem rank_tail (R:X→ₗ[ℝ]W) (H:W→ₗ[ℝ]V) (T:W→ₗ[ℝ]Y) (a:Y→ₗ[ℝ]V)
    (coord:∀ w,H w=0 → T w=0 → w=0) (onto:Surjective ((H+a.comp T).comp R)):
    let P:=(H+a.comp T).comp R
    Module.finrank ℝ ((T.comp R).domRestrict P.ker).range+Module.finrank ℝ V=Module.finrank ℝ R.range := by
  intro P
  let G:=R.domRestrict P.ker
  let D:=T.domRestrict G.range
  have hi:Injective D:=by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro u hu
    change D u=0 at hu
    change u=0
    apply Subtype.ext
    obtain ⟨x,hx⟩:=u.property
    have hp:(H+a.comp T) u.val=0:=by rw [←hx];exact x.property
    have hz:T u.val=0:=hu
    apply coord _ _ hz
    change H u.val+a (T u.val)=0 at hp
    simpa only [hz,map_zero,add_zero] using hp
  have hRange:((T.comp R).domRestrict P.ker).range=D.range:=by
    ext y;constructor
    · rintro ⟨x,rfl⟩;exact ⟨⟨G x,x,rfl⟩,rfl⟩
    · rintro ⟨⟨u,x,rfl⟩,rfl⟩;exact ⟨x,rfl⟩
  rw [hRange,LinearMap.finrank_range_of_inj hi]
  exact OriginalPlaneRank.transverse R (H+a.comp T) onto
#print axioms rank_tail
end ConditionalPowers.OriginalGrassmannChart

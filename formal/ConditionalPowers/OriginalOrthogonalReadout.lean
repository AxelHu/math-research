import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
noncomputable section
open Function
namespace ConditionalPowers.OriginalOrthogonalReadout
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- The original matrix readout is literally an invertible output
coordinate change of orthogonal projection onto the represented plane. -/
theorem factor (Q:X→L[ℝ]Y) (onto:Surjective Q):
    ∃ d:Q.kerᗮ≃L[ℝ]Y,Q=d.toContinuousLinearMap.comp Q.kerᗮ.orthogonalProjection:=by
  let U:=Q.kerᗮ
  let f:=Q.comp U.subtypeL
  have e (x:X):Q x=f (U.orthogonalProjection x):=by
    have h:=Submodule.sub_starProjection_mem_orthogonal (K:=U) x
    have eq:Uᗮ=Q.ker:=Submodule.orthogonal_orthogonal _
    rw [eq] at h
    change Q (x-U.starProjection x)=0 at h
    rw [map_sub,sub_eq_zero] at h;exact h
  have si:Surjective f:=by intro y;obtain ⟨x,rfl⟩:=onto y;exact ⟨_,(e x).symm⟩
  have inj:Injective f:=by
    apply LinearMap.ker_eq_bot.mp;apply eq_bot_iff.mpr;intro x hx
    have both:(x:X)∈Q.ker⊓Q.kerᗮ:=⟨hx,x.property⟩
    have b:Q.ker⊓Q.kerᗮ=⊥:=Q.ker.orthogonal_disjoint.eq_bot
    have zx:(x:X)=0:=by rwa [b,Submodule.mem_bot] at both
    exact Subtype.ext zx
  let d:U≃L[ℝ]Y:=(LinearEquiv.ofBijective f.toLinearMap ⟨inj,si⟩).toContinuousLinearEquiv
  exact ⟨d,ContinuousLinearMap.ext e⟩
#print axioms factor
end ConditionalPowers.OriginalOrthogonalReadout

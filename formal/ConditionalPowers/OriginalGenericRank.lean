import ConditionalPowers.OriginalAnalyticRankTests
import Mathlib.Data.Nat.Lattice
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalGenericRank
variable {X F Z:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
def value (G:F→Z) (U:Set F):ℕ:=sSup ((fun x=>Module.finrank ℝ (fderiv ℝ G x).range) '' U)
theorem data (G:F→Z) {U:Set F} (ne:U.Nonempty):
    (∀ z∈U,Module.finrank ℝ (fderiv ℝ G z).range≤value G U) ∧
    (∃ z∈U,Module.finrank ℝ (fderiv ℝ G z).range=value G U) ∧ value G U≤Module.finrank ℝ Z:=by
  let R:=fun z=>Module.finrank ℝ (fderiv ℝ G z).range
  have bd:BddAbove (R '' U):=by
    refine ⟨Module.finrank ℝ Z,?_⟩;rintro _ ⟨x,_,rfl⟩;exact Submodule.finrank_le _
  obtain ⟨z,hz,eq⟩:=Nat.sSup_mem (ne.image R) bd
  exact ⟨fun x hx=>le_csSup bd ⟨x,hx,rfl⟩,⟨z,hz,eq⟩,eq.symm.trans_le (show R z≤Module.finrank ℝ Z from Submodule.finrank_le _)⟩
omit [FiniteDimensional ℝ Z] in
/-- A surjective change of input derivative does not change the actual range subspace, not merely the rank. -/
theorem range_change (e:X≃ₜF) (an:∀ z,AnalyticAt ℝ e z) (inv:∀ z,AnalyticAt ℝ e.symm z)
    {G:F→Z} {x:X} (g:AnalyticAt ℝ G (e x)):
    (fderiv ℝ (G∘e) x).range=(fderiv ℝ G (e x)).range:=by
  have h:HasFDerivAt (fun y:F=>e (e.symm y)) ((fderiv ℝ e x).comp (fderiv ℝ e.symm (e x))) (e x):=by
    simpa only [e.symm_apply_apply] using (an (e.symm (e x))).differentiableAt.hasFDerivAt.comp (e x) (inv _).differentiableAt.hasFDerivAt
  have ii:((fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)))=ContinuousLinearMap.id ℝ F:=by
    have d:=h.fderiv
    simpa only [e.apply_symm_apply,show (fun y:F=>y)=id from rfl,fderiv_id] using d.symm
  have onto:Surjective (fderiv ℝ e x):=fun v=>⟨fderiv ℝ e.symm (e x) v,congrArg (fun D:F→L[ℝ]F=>D v) ii⟩
  rw [(g.differentiableAt.hasFDerivAt.comp x (an x).differentiableAt.hasFDerivAt).fderiv]
  ext v;constructor
  · rintro ⟨w,rfl⟩;exact ⟨_,rfl⟩
  · rintro ⟨y,rfl⟩;obtain ⟨w,rfl⟩:=onto y;exact ⟨_,rfl⟩
omit [FiniteDimensional ℝ Z] in
theorem unchanged (e:X≃ₜF) (an:∀ z,AnalyticAt ℝ e z) (inv:∀ z,AnalyticAt ℝ e.symm z)
    {G:F→Z} {U:Set F} (g:AnalyticOnNhd ℝ G U):value (G ∘ e) (e ⁻¹' U)=value G U:=by
  apply congrArg sSup
  ext d;constructor
  · rintro ⟨x,hx,eq⟩;refine ⟨e x,hx,?_⟩
    exact (congrArg (fun W:Submodule ℝ Z=>Module.finrank ℝ W) (range_change e an inv (g _ hx))).symm.trans eq
  · rintro ⟨y,hy,eq⟩;refine ⟨e.symm y,by simpa using hy,?_⟩
    have atY:AnalyticAt ℝ G (e (e.symm y)):=by simpa using g y hy
    exact (congrArg (fun W:Submodule ℝ Z=>Module.finrank ℝ W) (range_change e an inv atY)).trans (by rw [show e (e.symm y)=y from e.apply_symm_apply y];exact eq)
#print axioms unchanged
end ConditionalPowers.OriginalGenericRank

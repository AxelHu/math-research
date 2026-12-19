import ConditionalPowers.OriginalPinSeparatedRows
import ConditionalPowers.OriginalStarReparamMotion
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalLengthStarRule
open OriginalStarMotion OriginalStarRows OriginalStarPatchMotion
variable {X Z:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
def packed {s:ℕ} (R:Fin s→Z→X→L[ℝ]ℝ) (a:Fin s→Z):X→L[ℝ]V s:=pack s (fun i=>R i (a i))
theorem pinrow {s:ℕ} (R:Fin s→Z→X→L[ℝ]ℝ) (a:Fin s→Z) (d:∀ i,DifferentiableAt ℝ (R i) (a i)) (v:Fin s→Z) (x:X) (i:Fin s):
    (fderiv ℝ (packed R) a v) x i=(fderiv ℝ (R i) (a i) (v i)) x:=by
  let D:=ContinuousLinearMap.pi (fun j=>(fderiv ℝ (R j) (a j)).comp (ContinuousLinearMap.proj (R:=ℝ) j))
  have h:HasFDerivAt (fun b:Fin s→Z=>fun j=>R j (b j)) D a:=hasFDerivAt_pi.mpr (fun j=>(d j).hasFDerivAt.comp a (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin s=>Z) j).hasFDerivAt)
  have eq:fderiv ℝ (packed R) a=(pack s).comp D:=((pack s).hasFDerivAt.comp a h).fderiv
  rw [eq]
  rfl
/-- Isolated row motion for the squared Jacobian transfers to the raw Jacobian. Multipliers vary with *their own* pin. Product-rule terms involving old rows cannot cancel transverse motion on the old kernel. -/
theorem motion {s:ℕ} (R:Fin s→Z→X→L[ℝ]ℝ) (c:Fin s→Z→ℝ) (a:Fin s→Z) (dr:∀ i,DifferentiableAt ℝ (R i) (a i))
    (dc:∀ i,DifferentiableAt ℝ (c i) (a i)) (nz:∀ i,c i (a i)≠0)
    (old:∀ i:Fin s,∃ v:Fin s→Z,row (fderiv ℝ (packed R) a v) i∉(packed R a).toLinearMap.dualMap.range):
    let S:=fun i z=>c i z • R i z
    ∀ i:Fin s,∃ v:Fin s→Z,row (fderiv ℝ (packed S) a v) i∉(packed S a).toLinearMap.dualMap.range ∧ ∀ j:Fin s,j≠i → row (fderiv ℝ (packed S) a v) j=0:=by
  classical
  intro S i;obtain ⟨v,hv⟩:=old i
  have ds (j):DifferentiableAt ℝ (S j) (a j):=(dc j).smul (dr j)
  let w:Fin s→Z:=Pi.single i (v i)
  have outside:row (fderiv ℝ (packed R) a w) i∉(packed R a).toLinearMap.dualMap.range:=by
    have eqrow:row (fderiv ℝ (packed R) a w) i=row (fderiv ℝ (packed R) a v) i:=by simpa only [if_pos rfl] using OriginalPinSeparatedRows.identity R a dr i i v
    rwa [eqrow]
  have formula (v:Fin s→Z) (x:X) (j:Fin s):fderiv ℝ (packed S) a v x j=c j (a j)*fderiv ℝ (packed R) a v x j+(fderiv ℝ (c j) (a j) (v j))*packed R a x j:=by
    rw [pinrow S a ds,pinrow R a dr]
    change (fderiv ℝ ((c j) • (R j)) (a j) (v j)) x=_
    rw [((dc j).hasFDerivAt.smul (dr j).hasFDerivAt).fderiv];rfl
  refine ⟨w,OriginalStarReparamMotion.outside (packed R a) (packed S a) _ _ (fun j=>c j (a j)) nz (fun j v=>fderiv ℝ (c j) (a j) (v j)) (fun _ _=>rfl) formula i w outside,?_⟩
  intro j ne
  simpa [w,ne] using OriginalPinSeparatedRows.identity S a ds i j v
#print axioms pinrow
#print axioms motion
end ConditionalPowers.OriginalLengthStarRule

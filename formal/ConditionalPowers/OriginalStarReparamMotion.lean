import ConditionalPowers.OriginalStarRows
import ConditionalPowers.OriginalStarPatchMotion
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalStarReparamMotion
open OriginalStarMotion OriginalStarRows
variable {X B:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
/-- If every output coordinate is relabeled by a nonvanishing scalar derivative, a pin derivative picks up a multiple of the old row. On the actual source kernel this extra term vanishes. This proves the outside-row part for the true length observable, not only for its square, once the true jets are inserted. -/
theorem outside {s:ℕ} (P Q:X→L[ℝ]V s) (D E:B→L[ℝ](X→L[ℝ]V s)) (c:Fin s→ℝ) (nz:∀ i,c i≠0)
    (dc:Fin s→B→ℝ) (val:∀ x i,Q x i=c i*P x i)
    (jet:∀ b x i,E b x i=c i*D b x i+dc i b*P x i)
    (i:Fin s) (b:B) (move:row (D b) i∉P.toLinearMap.dualMap.range):
    row (E b) i∉Q.toLinearMap.dualMap.range:=by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator] at move ⊢
  push Not at move ⊢
  obtain ⟨w,wa,wb⟩:=move
  change P w=0 at wa
  change D b w i≠0 at wb
  have v:Q w=0:=by ext j;simpa [wa] using val w j
  refine ⟨w,v,?_⟩
  change E b w i≠0
  simpa [jet,wa] using mul_ne_zero (nz i) wb
/-- The derivatives of other arms remain literally zero along a change of one pin. -/
theorem others {s:ℕ} (P:X→L[ℝ]V s) (D E:B→L[ℝ](X→L[ℝ]V s)) (c:Fin s→ℝ) (dc:Fin s→B→ℝ)
    (jet:∀ b x i,E b x i=c i*D b x i+dc i b*P x i) (j:Fin s) (b:B) (dz:row (D b) j=0) (cz:dc j b=0):
    row (E b) j=0:=by
  ext x;have zero:D b x j=0:=congrArg (fun l:Module.Dual ℝ X=>l x) dz
  change E b x j=0
  simp [jet,cz,zero]
#print axioms outside
#print axioms others
end ConditionalPowers.OriginalStarReparamMotion

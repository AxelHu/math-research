import ConditionalPowers.OriginalLengthStarJet
import ConditionalPowers.OriginalLengthStarRule
import ConditionalPowers.OriginalLengthStarStrict
import Mathlib.Tactic
noncomputable section
open Set Filter Topology Function
namespace ConditionalPowers.OriginalLengthStarMotion
open OriginalMixedStarArms OriginalMixedStarEdges OriginalMixedStarJet OriginalMixedStarRows OriginalLengthStarRows OriginalLengthStarJet
open OriginalStarMotion OriginalStarRows PhysicalJointRows
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
set_option maxHeartbeats 1400000 in
/-- The genuine (varying) norm factors and their pin derivatives have been inserted; a true isolated out-of-row derivative for every length or dot follows at the original pair. -/
theorem move {s:ℕ} (E:Fin s→Edge Y) (G:X→Y) (T:Fin s→X→X) (z:(Fin s→X)×X) (hT:∀ i,AnalyticAt ℝ (T i) (z.1 i))
    (ha:∀ i,AnalyticAt ℝ G (T i (z.1 i))) (hx:AnalyticAt ℝ G z.2) (sep:∀ i,G z.2≠G (T i (z.1 i))):
    let P:=matrix (arm ∘ E) G T z
    let D:=pinDer (arm ∘ E) G T z
    let Q:=mat E G T z
    let D':=dp E G T z
    Surjective P → (∀ i:Fin s,∃ v:Fin s→X,row (D v) i∉P.toLinearMap.dualMap.range) →
    Surjective Q ∧ ∀ i:Fin s,∃ v:Fin s→X,row (D' v) i∉Q.toLinearMap.dualMap.range ∧ ∀ j:Fin s,j≠i → row (D' v) j=0:=by
  classical
  intro P D Q D' hp move
  let r:=fun i:Fin s=>fun w:X=>R (arm (E i)) G z.2 (T i w)
  let c':=fun i:Fin s=>fun w:X=>weight (E i) (G (T i w)) (G z.2)
  have dr (i):DifferentiableAt ℝ (r i) (z.1 i):=by
    let A:=fun w:X=>(w,z.2)
    have an:AnalyticAt ℝ A (z.1 i):=analyticAt_id.prod analyticAt_const
    exact ((OriginalMixedStarRows.analytic (arm (E i)) G (T i) (z.1 i) z.2 (hT i) (ha i) hx (sep i)).comp (f:=A) an).differentiableAt
  have dc (i):DifferentiableAt ℝ (c' i) (z.1 i):=by
    have h:AnalyticAt ℝ (fun w:X=>(G (T i w),G z.2)) (z.1 i):=((ha i).comp (hT i)).prod analyticAt_const
    exact ((OriginalLengthStarRows.smooth (E i) _ (sep i)).comp _ h.contDiffAt).differentiableAt (by norm_num)
  have nz (i):c' i (z.1 i)≠0:=nonzero (E i) _ _ (sep i)
  have sqjet:=OriginalMixedStarJet.analytic (arm ∘ E) G T z hT ha hx sep
  have a:D=fderiv ℝ (OriginalLengthStarRule.packed r) z.1:=(OriginalMixedStarJet.actual (arm ∘ E) G T z sqjet.1).fderiv.symm
  have rawjet:=OriginalLengthStarJet.smooth E G T z hT ha hx sep
  have b:D'=fderiv ℝ (OriginalLengthStarRule.packed (fun i w=>c' i w • r i w)) z.1:=(at_pin E G T z (rawjet.2.1.differentiableAt (by norm_num))).fderiv.symm
  refine ⟨OriginalLengthStarStrict.onto P Q (fun i=>c' i (z.1 i)) nz (fun _ _=>rfl) hp,?_⟩
  rw [b]
  rw [a] at move
  exact OriginalLengthStarRule.motion r c' z.1 dr dc nz move
#print axioms move
end ConditionalPowers.OriginalLengthStarMotion

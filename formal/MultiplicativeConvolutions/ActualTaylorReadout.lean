import MultiplicativeConvolutions.ActualAffineMixture
import MultiplicativeConvolutions.RootRepresentativeDistance
import Mathlib.Analysis.Calculus.FDeriv.Measurable
/-! Match the differential of the actual input map with the signed, centered block readout. The translation may depend on the representative. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualTaylorReadout
open Set MeasureTheory
open MultiplicativeConvolutions.ActualAffineMixture MultiplicativeConvolutions.ActualDifferentialRows
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.OriginalLocalCylinderPartition
open MultiplicativeConvolutions.ActualClockRescaling MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.TrueRepresentativeMixture MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.ActualBoundedFinalStates MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CoordinateBallEnergy MultiplicativeConvolutions.CanonicalBlockModel
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ} {m : I→ℕ} {E : I→Set ℝ}
  (Src : ∀ i,CodingData (E i) (m i)) (s : ∀ i,Fin (m i)→ℝ)
  {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
def approx (F : (I→ℝ)→Fin q→ℝ) (x y : I→ℝ) := eucl (F x + fderiv ℝ F x (y-x))
omit [DecidableEq I] in
theorem measurable_approx (F : (I→ℝ)→Fin q→ℝ) (hf : Measurable F) :
    Measurable (fun xy : (I→ℝ)×(I→ℝ)=>approx F xy.1 xy.2) := by
  apply continuous_eucl.measurable.comp
  apply Measurable.add (hf.comp measurable_fst)
  exact (continuous_fst.clm_apply continuous_snd).measurable.comp
    (((measurable_fderiv ℝ F).comp measurable_fst).prodMk (measurable_snd.sub measurable_fst))
theorem actual_centered {m₀ : I→ℕ} [∀ i,NeZero (m₀ i)] {E₀ : I→Set ℝ} (C : ∀ i,CodingData (E₀ i) (m₀ i))
    (u v : ∀ i,Fin (m₀ i)) {h : ℕ} (hh : 1<h) (F : (I→ℝ)→Fin q→ℝ) (t : ℝ) (w : Path m) (x y : I→ℝ) :
    let d:=fun i=>(canonicalCoding (C i) (u i) (v i) hh).center
    let z:=advance s ha hA t (origin I) w
    let c:=approx F x (rootAffine Src s ha hA t w d)
    approx F x (rootAffine Src s ha hA t w y)=linearized C u v hh (differentialMatrix F x) z c (Real.exp (-t)) y := by
  intro d z c
  let v₀:=fun i=>(z i).2*(y i-d i)
  have he : rootAffine Src s ha hA t w y-x=(rootAffine Src s ha hA t w d-x)+Real.exp (-t)•v₀:=by
    funext i
    change rootAffine Src s ha hA t w y i-x i=(rootAffine Src s ha hA t w d i-x i)+Real.exp (-t)*((z i).2*(y i-d i))
    rw [true_affine_scale Src s ha hA t w y i,true_affine_scale Src s ha hA t w d i];dsimp [z];ring
  have hP : matrixRead (differentialMatrix F x) v₀=fderiv ℝ F x v₀:=differentialMatrix_mulVec F x v₀
  change eucl (F x+fderiv ℝ F x (rootAffine Src s ha hA t w y-x))=
    eucl (F x+fderiv ℝ F x (rootAffine Src s ha hA t w d-x))+Real.exp (-t)•eucl (matrixRead (differentialMatrix F x) v₀)
  rw [he,map_add,map_smul,hP]
  apply WithLp.ofLp_injective
  change F x+(fderiv ℝ F x (rootAffine Src s ha hA t w d-x)+Real.exp (-t)•fderiv ℝ F x v₀)=_
  rw [←add_assoc];rfl
end MultiplicativeConvolutions.ActualTaylorReadout

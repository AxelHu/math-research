import MultiplicativeConvolutions.TrueCylinderGeometry
import MultiplicativeConvolutions.GlobalAnalyticSublevel

/-! On each actual clock cylinder the law of the physical point is its
true cylinder mass times the affine image of a fresh independent copy
of the original heterogeneous product. No assumption of independence
between the final state and the cylinder representative is made. -/
noncomputable section
namespace MultiplicativeConvolutions.TrueCylinderResampling
open Set MeasureTheory Filter
open MultiplicativeConvolutions.OriginalLocalCylinderPartition
open MultiplicativeConvolutions.RootClockCylinders
open MultiplicativeConvolutions.TrueCylinderGeometry
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.CodedCylinderDiameters
open MultiplicativeConvolutions.DependentShiftedCuts
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (b s : ∀ i,Fin (m i)→ℝ) (hAff : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
def pathLaw := Measure.pi (fun i=>law (μ i))
def sourceLaw := Measure.pi (fun i=>rawLaw (C i) (μ i))
def rootAffine (t : ℝ) (x : Path m) (z : I→ℝ) (i : I) :=
  wordMap (C i).S (rootCut s ha hA t x i) (x i) 0+prefixSlope (s i) (x i) (rootCut s ha hA t x i)*z i

theorem point_law : (pathLaw μ).map (point C)=sourceLaw C μ :=
  Measure.pi_map_pi (fun i=>(C i).code_measurable.aemeasurable)

omit [Fintype I] in
theorem measurable_rootAffine (t : ℝ) (x : Path m) : Measurable (rootAffine C s ha hA t x) :=
  measurable_pi_lambda _ (fun i=>measurable_const.add (measurable_const.mul (measurable_pi_apply i)))

omit [Fintype I] in
include hAff in
theorem whole_tail_identity (t : ℝ) (x y : Path m) (he : key s ha hA t x=key s ha hA t y) :
    point C y=rootAffine C s ha hA t x (point C (armTails (clockWord s ha hA t x) y)) := by
  funext i
  let n := rootCut s ha hA t x i
  let z := (C i).code (fun j=>y i (n+j))
  have hx := (key_eq_iff s ha hA t x y).1 he i
  change (C i).code (y i)=wordMap (C i).S n (x i) 0+prefixSlope (s i) (x i) n*z
  rw [code_at_prefix (C i) (y i) n,←wordMap_same_prefix (C i) n hx,
    prefix_affine (C i) (b i) (s i) (hAff i) (x i) n z 0,sub_zero]

include hAff in
theorem resample_actual_cylinder (t : ℝ) (x : Path m) :
    let A := {y | key s ha hA t y=key s ha hA t x}
    ((pathLaw μ).restrict A).map (point C)=(pathLaw μ) A • (sourceLaw C μ).map (rootAffine C s ha hA t x) := by
  intro A
  let T := armTails (clockWord s ha hA t x)
  let F := rootAffine C s ha hA t x
  have hm : Measurable F := measurable_rootAffine C s ha hA t x
  have hT : Measurable T := measurable_armTails _
  have hX : Measurable (point C) := (point_continuous C).measurable
  have hA' : MeasurableSet A := (measurable_key s ha hA t) (measurableSet_singleton _)
  have htail : ((pathLaw μ).restrict A).map T=(pathLaw μ) A • pathLaw μ := by
    rw [show A=stopCell (clockWord s ha hA t x) from cell_is_stopCell s ha hA t x]
    exact armTails_restrict_map μ _
  have he : point C =ᵐ[(pathLaw μ).restrict A] (F ∘ point C) ∘ T := by
    filter_upwards [ae_restrict_mem hA'] with y hy
    exact whole_tail_identity C b s hAff ha hA t x y (show key s ha hA t y=key s ha hA t x from hy).symm
  rw [Measure.map_congr he,←Measure.map_map (hm.comp hX) hT,htail,Measure.map_smul,←Measure.map_map hm hX,point_law]

theorem cell_positive (hp : ∀ i j,0<μ i {j}) (t : ℝ) (x : Path m) :
    0<(pathLaw μ) {y | key s ha hA t y=key s ha hA t x} := by
  rw [cell_is_stopCell,pathLaw,stopCell,Measure.pi_pi]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr;intro i _
  rw [MultiplicativeConvolutions.StoppedCylinders.cell,mass_prependWord_image _ _ MeasurableSet.univ,measure_univ,mul_one]
  generalize List.ofFn ((clockWord s ha hA t x i).snd)=w
  induction w with
  | nil => simp [wordMass]
  | cons j w ih => exact mul_ne_zero (hp i j).ne' ih
end MultiplicativeConvolutions.TrueCylinderResampling

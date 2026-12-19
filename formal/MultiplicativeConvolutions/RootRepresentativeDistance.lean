import MultiplicativeConvolutions.TrueRepresentativeMixture
import MultiplicativeConvolutions.ActualBoundedFinalStates
/-! Quantitative support of the true coupled resampling: a fresh affine input lies within the correctly signed original cylinder and at distance at most D exp(-t) from its representative. -/
noncomputable section
namespace MultiplicativeConvolutions.RootRepresentativeDistance
open MeasureTheory Set
open MultiplicativeConvolutions.TrueCylinderResampling MultiplicativeConvolutions.OriginalLocalCylinderPartition
open MultiplicativeConvolutions.TrueCylinderGeometry MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RootClockCylinders MultiplicativeConvolutions.CompactSubsystemCoding
variable {I : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (b s : ∀ i,Fin (m i)→ℝ) (hAff : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
def diameter := ∑ i,max ((C i).D) 0
theorem diameter_nonnegative : 0≤diameter C:=Finset.sum_nonneg (fun _ _=>le_max_right _ _)
theorem fresh_mem : ∀ᵐ y ∂sourceLaw C μ,∀ i,y i∈E i:=by
  rw [←point_law C μ]
  apply ae_all_iff.mpr
  intro i
  apply (ae_map_iff (point_continuous C).measurable.aemeasurable ((measurable_pi_apply i) (C i).compact.isClosed.measurableSet)).2
  exact Filter.Eventually.of_forall (fun w=>(C i).code_mem (w i))
include hAff in
theorem close_to_rep (hs : ∀ i j,0<abs (s i j)) (t : ℝ) (w : Path m) (y : I→ℝ) (hy : ∀ i,y i∈E i) :
    ‖rootAffine C s ha hA t w y-point C w‖≤Real.exp (-t)*diameter C := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le (diameter_nonnegative C))).2
  intro i
  let n:=rootCut s ha hA t w i
  let yi:=(C i).code (fun j=>w i (n+j))
  have hp : point C w i=wordMap (C i).S n (w i) 0+prefixSlope (s i) (w i) n*yi:=by
    change (C i).code (w i)=_
    rw [code_at_prefix (C i) (w i) n,prefix_affine (C i) (b i) (s i) (hAff i) _ n yi 0,sub_zero]
  have hD:= (C i).diameter_bound _ (hy i) yi ((C i).code_mem _)
  rw [Real.dist_eq] at hD
  have hD' := hD.trans ((le_max_left ((C i).D) 0).trans (Finset.single_le_sum (fun j _=>le_max_right ((C j).D) 0) (Finset.mem_univ i)))
  have hcut:=firstCut_reaches (clockDuration (s i)) ha (hA i) (w i) t
  have hr : |prefixSlope (s i) (w i) n|≤Real.exp (-t):=by rw [prefix_abs_slope _ (hs i)];exact Real.exp_le_exp.mpr (neg_le_neg hcut)
  change |(wordMap (C i).S n (w i) 0+prefixSlope (s i) (w i) n*y i)-point C w i|≤_
  rw [hp,show wordMap (C i).S n (w i) 0+prefixSlope (s i) (w i) n*y i-(wordMap (C i).S n (w i) 0+prefixSlope (s i) (w i) n*yi)=prefixSlope (s i) (w i) n*(y i-yi) by ring,abs_mul]
  exact mul_le_mul hr hD' (abs_nonneg _) (Real.exp_pos _).le
end MultiplicativeConvolutions.RootRepresentativeDistance

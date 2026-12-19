import MultiplicativeConvolutions.BlockLabelMultiplicity
import MultiplicativeConvolutions.CanonicalBlockModel
import MultiplicativeConvolutions.FinitePosteriorTable
import MultiplicativeConvolutions.EntropyDepthBudget
import MultiplicativeConvolutions.SourceClockBounds

/-! All clock, probability and readout data for the canonical block
process follow from the original probabilities and single-letter
contractions. The lower clock bound grows linearly with block length. -/
noncomputable section
namespace MultiplicativeConvolutions.CanonicalRateParameters
open Filter Set Finset MeasureTheory
open MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.FinitePosteriorTable
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical
variable {m h : ℕ} [NeZero m]
def blockWeight (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (h : ℕ) (j : BlockCode m h) :=
    (encodedBlockMeasure h μ).real {j}
def labelTime (s : Fin m→ℝ) (u v : Fin m) (hh : 1<h) (y : Letter s u v hh) := -Real.log |y.val.1|

omit [NeZero m] in
theorem block_weight_positive (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (hp : ∀ j,0<μ {j}) (j : BlockCode m h) :
    0<blockWeight μ h j := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [encodedBlockMeasure_atom,Measure.pi_singleton]
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>(hp _).ne')

omit [NeZero m] in
theorem block_weight_sum (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (h : ℕ) :
    ∑ j,blockWeight μ h j=1 := sum_atoms (encodedBlockMeasure h μ)

omit [NeZero m] in
theorem block_measure_weight (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (j : BlockCode m h) :
    encodedBlockMeasure h μ {j}=ENNReal.ofReal (blockWeight μ h j) :=
  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

theorem block_time_min (s : Fin m→ℝ) (hs : ∀ j,0 < abs (s j)) {a : ℝ} (ha : ∀ j,a≤clockDuration s j) (j : BlockCode m h) :
    (h:ℝ)*a≤clockDuration (encodedSlope (h:=h) s) j := block_clock_lower s hs ha (decode j)

theorem label_time_min (s : Fin m→ℝ) (u v : Fin m) (hh : 1<h) (hs : ∀ j,0 < abs (s j)) {a : ℝ}
    (ha : ∀ j,a≤clockDuration s j) (y : Letter s u v hh) : (h:ℝ)*a≤labelTime s u v hh y := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp y.property
  change (h:ℝ)*a≤-Real.log |y.val.1|
  rw [←hj]
  exact block_time_min s hs ha j

theorem block_time_max (s : Fin m→ℝ) (hs : ∀ j,0 < abs (s j)) {W : ℝ} (hW : ∀ j,clockDuration s j≤W) (j : BlockCode m h) :
    clockDuration (encodedSlope (h:=h) s) j≤(h:ℝ)*W := by
  change -Real.log |prefixSlope s (extendBlock (decode j)) h|≤_
  rw [prefix_abs_slope s hs,Real.log_exp,neg_neg]
  simpa only [Nat.zero_add,elapsed,Finset.range_zero,Finset.sum_empty,zero_add] using elapsed_upper_extra (clockDuration s) hW (extendBlock (decode j)) 0 h

omit [NeZero m] in
theorem original_bound {E : Set ℝ} (C : CodingData E m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (B : ℕ) (hB : C.D+|C.center|≤B) : ∀ᵐ (x : ℝ) ∂rawLaw C μ,|x|≤(B:ℝ) := by
  change ∀ᵐ (x : ℝ) ∂(law μ).map C.code,_
  rw [ae_map_iff C.code_measurable.aemeasurable]
  · apply Eventually.of_forall;intro w
    have hc := C.diameter_bound _ (C.code_mem w) _ C.center_mem
    rw [Real.dist_eq] at hc
    calc
      |C.code w| = |C.code w-C.center+C.center| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hc (le_refl |C.center|)).trans hB)
  · exact (measurableSet_le continuous_abs.measurable measurable_const)
end MultiplicativeConvolutions.CanonicalRateParameters

import MultiplicativeConvolutions.CorrelationGridBound
import MultiplicativeConvolutions.BareAffineSystem

/-! The lower small-ball correlation dimension is bounded by lower Shannon dimension on any bounded real probability. Consequently the original Banaji–Yu product-of-measures conclusion follows from its correlation-dimension hypothesis (without even requiring positive support). -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCorrelationDimension
open Set MeasureTheory Filter Topology
open MultiplicativeConvolutions.CorrelationGridBound MultiplicativeConvolutions.BareAffineSystem
open MultiplicativeConvolutions.ScalarEntropyDimension MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.CanonicalRateParameters MultiplicativeConvolutions.ProductObservation
def lowerCorrelation (μ : Measure ℝ) := liminf (fun t : ℝ=>(-Real.log (closeMass μ t))/t) atTop
theorem correlation_le_entropy (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : ℕ) (hB : ∀ᵐ x ∂μ,|x|≤(B:ℝ)) :
    lowerCorrelation μ ≤ lowerDimension μ:=by
  apply liminf_le_liminf
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_le_div_of_nonneg_right (comparison μ B hB t) ht.le
  · apply isBoundedUnder_of_eventually_ge (a:=0)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hc : closeMass μ t≤1:=by
      unfold closeMass
      exact (measureReal_mono (subset_univ _) (measure_ne_top (μ.prod μ) _)).trans_eq (by simp)
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hc)) ht.le
  · apply isCoboundedUnder_ge_of_eventually_le (atTop : Filter ℝ) (x:=(2:ℝ))
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (Real.log (4*(B:ℝ)+3))] with t ht hL
    rw [true_marginal_grid μ B hB]
    apply (div_le_iff₀ ht).mpr
    linarith only [marginal_upper μ B ht.le,hL]
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)]
theorem product_of_correlation_dimensions (b s : ∀ i,Fin (m i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (hp : ∀ i j,0<μ i {j})
    (hz : ∀ i,laws b s hs μ i {0}≠1) (hd : 1<∑ i,lowerCorrelation (laws b s hs μ i)) :
    (Measure.pi (laws b s hs μ)).map observation≪volume:=by
  apply bare_product b s hs μ hp hz
  apply hd.trans_le
  apply Finset.sum_le_sum
  intro i _
  let C:=invariantCode (b i) (s i) (hs i)
  change lowerCorrelation (GlobalAnalyticSublevel.rawLaw C (μ i)) ≤ lowerDimension (GlobalAnalyticSublevel.rawLaw C (μ i))
  exact correlation_le_entropy _ _ (original_bound C (μ i) ⌈C.D+|C.center|⌉₊ (Nat.le_ceil _))
end MultiplicativeConvolutions.OriginalCorrelationDimension

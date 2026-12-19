import MultiplicativeConvolutions.AttractorEntropyFactors
import MultiplicativeConvolutions.OriginalArithmeticProduct

/-! The set part of Theorem 1.1, including nonzero singleton factors, actual compact attractors with overlaps, and the original Hausdorff dimension assumption. Together with the coded measure theorem, no measure-theorem placeholder remains. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalArithmeticProductSet
open Set MeasureTheory
open MultiplicativeConvolutions.AttractorEntropyFactors MultiplicativeConvolutions.OriginalArithmeticProduct
open MultiplicativeConvolutions.SetProductReduction MultiplicativeConvolutions.CompactSubsystemDimension
open MultiplicativeConvolutions.PrefixFrostmanMass MultiplicativeConvolutions.ProductObservation
open MultiplicativeConvolutions.IntegerGridMarginal MultiplicativeConvolutions.GlobalAnalyticSublevel
open scoped ENNReal NNReal
variable {I : Type*} [Fintype I]
theorem arithmetic_product_set (E : I→Set ℝ) (A : ∀ i,Attractor (E i)) (hzero : ∀ i,∃ x∈E i,x≠(0:ℝ))
    (hDim : 1<∑ i,dimH (E i)) : 0<volume (observation '' Set.univ.pi E) := by
  classical
  obtain ⟨s,hs,hs'⟩:=choose_strict_lower_exponents E hDim
  let G (i : I):=Classical.choice (choose_factor (E i) (A i) (hzero i) (s i) (hs' i))
  choose b c hc hC using fun i j=>line_similarity_affine ((G i).code.S j) ((G i).pos j)
  have hS : (1:ℝ)<∑ i,(s i:ℝ):=by
    have hh:=(ENNReal.toReal_lt_toReal ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr (fun i _=>ENNReal.coe_ne_top))).mpr hs
    simpa only [ENNReal.toReal_one,ENNReal.toReal_sum (fun i _=>ENNReal.coe_ne_top),ENNReal.coe_toReal] using hh
  have hD:=hS.trans_le (Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>(G i).information))
  apply positive_product_of_ac E (fun i=>(A i).compact) (fun i=>codedLaw (G i).code)
    (fun i=>(mem_ae_iff_prob_eq_one (A i).compact.measurableSet).mpr (G i).carries)
  exact arithmetic_product (fun i=>(G i).code) (fun i=>symbol ((G i).n+1)) b c hC
    (fun i j=>by rw [hc i j];exact ⟨(G i).pos j,((G i).code.ratio_bounds j).2.trans_lt (G i).code.β_lt_one⟩)
    (fun i j=>by simp [symbol]) (fun i=>(G i).nonzero) hD
end MultiplicativeConvolutions.OriginalArithmeticProductSet

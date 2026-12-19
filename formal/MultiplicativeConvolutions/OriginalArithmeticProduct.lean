import MultiplicativeConvolutions.ScalarProjectionBridge
import MultiplicativeConvolutions.ScalarEntropyDimension
import MultiplicativeConvolutions.ProductLawSplitting

/-! The measure part of Theorem 1.1, including arbitrary nonzero constant coordinates. All the laws are independent original finite self-similar codes; neither the nonpoint condition nor the number of active coordinates is an extra hypothesis. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalArithmeticProduct
open MeasureTheory Set Filter
open MultiplicativeConvolutions.ScalarProjectionBridge MultiplicativeConvolutions.ScalarEntropyDimension
open MultiplicativeConvolutions.ProductLawSplitting MultiplicativeConvolutions.ProductObservation
open MultiplicativeConvolutions.OriginalTheoremOneTwo MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.IntegerGridMarginal MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.GlobalAnalyticSublevel
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (b s : ∀ i,Fin (m i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
include hC in
theorem nonpoint_product (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1) (hp : ∀ i j,0<μ i {j})
    (hn : ∀ i,(rawLaw (C i) (μ i)).support.Nontrivial)
    (hDim : 1<∑ i,lowerDimension (rawLaw (C i) (μ i))) : (sourceLaw C μ).map observation≪volume := by
  classical
  have hsum : (∑ i,lowerDimension (rawLaw (C i) (μ i)))≤(Fintype.card I:ℝ):=by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _=> (1:ℝ)) (fun i _=>coded_dimension_le_one (C i) (μ i))
  have hk : 1<Fintype.card I:=by exact_mod_cast hDim.trans_le hsum
  letI : Nonempty I:=Fintype.card_pos_iff.mp (by omega)
  obtain ⟨h,_⟩:=original_theorem_one_two C μ b s hC hs hp hn isOpen_univ isPreconnected_univ
    (scalarOut observation) (scalar_analytic _ analytic_observation) hk
    (scalar_rank _ analytic_observation maximal_rank) (by simpa using hDim)
  rw [Measure.restrict_univ] at h
  exact scalar_ac _ _ continuous_observation.measurable h

include hC in
theorem arithmetic_product (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1)
    (hp : ∀ i j,0<μ i {j}) (hz : ∀ i,rawLaw (C i) (μ i) {0}≠1)
    (hDim : 1<∑ i,lowerDimension (rawLaw (C i) (μ i))) :
    (Measure.pi (fun i=>rawLaw (C i) (μ i))).map observation≪volume := by
  classical
  let ν (i : I):=rawLaw (C i) (μ i)
  let p (i : I):=(ν i).support.Nontrivial
  have hd (i : {i // ¬p i}) := point_or_nontrivial (ν i) i.property
  have hdim0 (i : {i // ¬p i}) : lowerDimension (ν i)=0:=by
    obtain ⟨z,he,_⟩:=hd i
    rw [he,dirac_dimension]
  have heq : (∑ i,lowerDimension (ν i))=∑ i : Subtype p,lowerDimension (ν i):=by
    rw [←Fintype.sum_subtype_add_sum_subtype p (fun i=>lowerDimension (ν i))]
    simp only [hdim0,Finset.sum_const_zero,add_zero]
  change 1<∑ i,lowerDimension (ν i) at hDim
  rw [heq] at hDim
  apply extend_product_ac ν p _ (nonpoint_product (fun i : Subtype p=>C i) (fun i=>μ i) (fun i=>b i) (fun i=>s i)
    (fun i=>hC i) (fun i=>hs i) (fun i=>hp i) (fun i=>i.property) hDim)
  intro i
  obtain ⟨z,he,hz'⟩:=hd i
  refine ⟨z,?_,hz'⟩
  intro h0
  apply hz i
  change ν i {0}=1
  rw [he,h0];simp
end MultiplicativeConvolutions.OriginalArithmeticProduct

import MultiplicativeConvolutions.FullSparkQuadratic

/-! The joint coordinate-square application of Corollary 1.3 with the all-minors full-spark hypothesis as stated, including the Euclidean joint output rather than separate scalar marginals. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalJointSquares
open Set Matrix MeasureTheory
open MultiplicativeConvolutions.FullSparkQuadratic MultiplicativeConvolutions.BareAffineSystem
open MultiplicativeConvolutions.ScalarEntropyDimension MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.CoordinateBallEnergy
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {q : ℕ} [NeZero q]
    (b s : ∀ i,Fin (m i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
theorem joint_full_spark_squares (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    (hDim : (q:ℝ)<∑ i,lowerDimension (laws b s hs μ i)) (A : Matrix (Fin q) I ℝ) (hA : FullSpark A)
    (c : I→ℝ) : (Measure.pi (laws b s hs μ)).map (fun x=>eucl (quadratic A c x))≪volume:=by
  classical
  have hsum : (∑ i,lowerDimension (laws b s hs μ i))≤(Fintype.card I:ℝ):=by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _=> (1:ℝ)) (fun i _=>coded_dimension_le_one (invariantCode _ _ (hs i)) (μ i))
  have hk : q<Fintype.card I:=by exact_mod_cast hDim.trans_le hsum
  letI : Nonempty I:=Fintype.card_pos_iff.mp (by omega)
  obtain ⟨h,_⟩:=bare_analytic b s hs μ hp hn isOpen_univ isPreconnected_univ (quadratic A c) (analytic_quadratic A c) hk (rank_on_subspace A c hA hk.le) hDim
  rwa [Measure.restrict_univ] at h
end MultiplicativeConvolutions.OriginalJointSquares

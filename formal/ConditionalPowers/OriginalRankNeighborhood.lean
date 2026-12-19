import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace ConditionalPowers.OriginalRankNeighborhood
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
/-- The lower rank at a matrix persists on an ordinary open
neighborhood, even when it is not the full possible rank. -/
theorem lower (A:X→L[ℝ]Y):
    ∀ᶠ B:X→L[ℝ]Y in 𝓝 A,Module.finrank ℝ A.range≤Module.finrank ℝ B.range:=by
  classical
  let W:Submodule ℝ Y:=A.range
  obtain ⟨I,hi⟩:=A.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective A.toLinearMap.range_rangeRestrict
  obtain ⟨Q,hq⟩:=W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let C:=fun B:X→L[ℝ]Y=>Q.comp (B.toLinearMap.comp I)
  have atA:C A=LinearMap.id:=by
    apply LinearMap.ext;intro w
    have e:A (I w)=W.subtype w:=congrArg Subtype.val (LinearMap.congr_fun hi w)
    change Q (A (I w))=w;rw [e];exact LinearMap.congr_fun hq w
  let f:=fun B=>(C B).det
  have cont:Continuous f:=by
    let b:=Module.finBasis ℝ W
    have entries (i j:Fin (Module.finrank ℝ W)):Continuous (fun B:X→L[ℝ]Y=>LinearMap.toMatrix b b (C B) i j):=by
      let ℓ:Y→L[ℝ]ℝ:=((b.coord i).comp Q).toContinuousLinearMap
      let ev:=(ContinuousLinearMap.apply ℝ Y) (I (b j))
      simp only [LinearMap.toMatrix_apply]
      exact ℓ.continuous.comp ev.continuous
    have eq (B:X→L[ℝ]Y):f B=∑ σ:Equiv.Perm (Fin (Module.finrank ℝ W)),((Equiv.Perm.sign σ:ℤ):ℝ)*∏ i,LinearMap.toMatrix b b (C B) (σ i) i:=by
      rw [←Matrix.det_apply',LinearMap.det_toMatrix]
    rw [funext eq]
    exact continuous_finset_sum _ fun σ _=>continuous_const.mul (continuous_finset_prod _ fun i _=>entries (σ i) i)
  have nz:f A≠0:=by simp [f,atA]
  filter_upwards [cont.continuousAt.eventually_ne nz] with B hb
  have inj:Injective (C B):=LinearMap.ker_eq_bot.mp (not_not.mp (mt (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr) hb))
  let j:=B.toLinearMap.rangeRestrict.comp I
  exact LinearMap.finrank_le_finrank_of_injective (f:=j) (fun x y he=>inj (congrArg (fun v:B.range=>Q (v:Y)) he))
/-- Compact stopping frames give one source/parameter radius, not a
frame-dependent choice. The original condition only needs to hold near
each individual base frame; neither global continuity nor compactness of
the full parameter probability is required. -/
theorem uniform_rectangle {A S K:Type*} [PseudoMetricSpace A] [PseudoMetricSpace S] [TopologicalSpace K]
    (p:A) (x:S) (F:Set K) (kc:IsCompact F) (G:Set ((A×S)×K))
    (atFrame:∀ u∈F,G∈𝓝 ((p,x),u)):
    ∃ r:ℝ,0<r ∧ ∀ a∈closedBall p r,∀ y∈closedBall x r,∀ u∈F,((a,y),u)∈G:=by
  have inside:({(p,x)}:Set (A×S))×ˢF⊆interior G:=by
    rintro ⟨v,u⟩ ⟨hv,hu⟩;rcases mem_singleton_iff.mp hv with rfl
    exact mem_interior_iff_mem_nhds.mpr (atFrame u hu)
  obtain ⟨U,W,o,_,pu,fw,inc⟩:=generalized_tube_lemma isCompact_singleton kc isOpen_interior inside
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp (o.mem_nhds (pu (mem_singleton _)))
  refine ⟨r/2,half_pos hr,?_⟩;intro a ha y hy u hu
  apply interior_subset (inc (show (a,y)∈U ∧ u∈W from ⟨sub ?_,fw hu⟩))
  rw [← ball_prod_same]
  exact ⟨closedBall_subset_ball (by linarith: r/2<r) ha,closedBall_subset_ball (by linarith:r/2<r) hy⟩
#print axioms lower
#print axioms uniform_rectangle
end ConditionalPowers.OriginalRankNeighborhood

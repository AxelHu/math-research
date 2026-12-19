import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

/-! Local equations are allowed to depend on the point. Surjectivity
of their derivative supplies an actual Hausdorff dimension bound on
the entire locus, with no regularity assumption on the locus. -/
noncomputable section
namespace MovingExceptions.Pins
open Module Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem local_fibre {S : Set E} {x : E}
    (f : E → F) (D : E →L[ℝ] F) (hd : HasStrictFDerivAt f D x)
    (hs : Function.Surjective D) (he : ∀ᶠ y in 𝓝[S] x, f y = f x) :
    ∃ U ∈ 𝓝[S] x, dimH U ≤ ↑(finrank ℝ E - finrank ℝ F) := by
  let K := D.toLinearMap.ker
  obtain ⟨L,hL⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  let R : E →L[ℝ] K := L.toContinuousLinearMap
  let M := R.prod D
  have hin : M.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have hy' : (R y,D y) = 0 := hy
    let t : K := ⟨y,congrArg Prod.snd hy'⟩
    have ht : R y = t := LinearMap.congr_fun hL t
    exact congrArg (fun v : K => v.val) (ht.symm.trans (congrArg Prod.fst hy'))
  have hdim : finrank ℝ F + finrank ℝ K = finrank ℝ E := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h
    exact h
  have hfull : M.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_prod]; omega)).mp (LinearMap.ker_eq_bot.mp hin)
  letI : CompleteSpace E := FiniteDimensional.complete ℝ _
  let e := (LinearEquiv.ofBijective M.toLinearMap ⟨LinearMap.ker_eq_bot.mp hin,
    LinearMap.range_eq_top.mp hfull⟩).toContinuousLinearEquiv
  let G := fun y => (R y,f y)
  have hg : HasStrictFDerivAt G e.toContinuousLinearMap x := R.hasStrictFDerivAt.prodMk hd
  let inv := hg.localInverse G e x
  obtain ⟨c,V,hv,hI⟩ := hg.to_localInverse.exists_lipschitzOnWith
  let j := fun z : K => (z,f x)
  let U := inv '' (V ∩ Set.range j)
  have hu : U ∈ 𝓝[S] x := by
    have hmem : ∀ᶠ y in 𝓝 x, G y ∈ V := hg.continuousAt hv
    filter_upwards [he,hg.eventually_left_inverse.filter_mono nhdsWithin_le_nhds,
      hmem.filter_mono nhdsWithin_le_nhds] with y hy hl hy'
    exact ⟨G y,⟨hy',R y,Prod.ext rfl hy.symm⟩,hl⟩
  have hj : ContDiff ℝ 1 j := by unfold j; fun_prop
  refine ⟨U,hu,?_⟩
  rw [show finrank ℝ E - finrank ℝ F = finrank ℝ K by omega]
  exact ((hI.mono inter_subset_left).dimH_image_le).trans
    ((dimH_mono inter_subset_right).trans hj.dimH_range_le)

theorem dimH_of_local_equations (S : Set E)
    (h : ∀ x ∈ S, ∃ (f : E → F) (D : E →L[ℝ] F),
      HasStrictFDerivAt f D x ∧ Function.Surjective D ∧
        ∀ᶠ y in 𝓝[S] x, f y = f x) :
    dimH S ≤ ↑(finrank ℝ E - finrank ℝ F) := by
  classical
  have hl (x : E) (hx : x ∈ S) :
      ∃ U ∈ 𝓝[S] x, dimH U ≤ ↑(finrank ℝ E - finrank ℝ F) := by
    obtain ⟨f,D,hd,hs,he⟩ := h x hx
    exact local_fibre f D hd hs he
  choose! U hu hd using hl
  obtain ⟨T,ht,hc,hs⟩ := TopologicalSpace.countable_cover_nhdsWithin hu
  apply (dimH_mono hs).trans
  rw [dimH_bUnion hc]
  exact iSup₂_le fun x hx => hd x (ht hx)

end MovingExceptions.Pins

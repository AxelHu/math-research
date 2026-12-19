import MultiplicativeConvolutions.OriginalTheoremOneTwo
import MultiplicativeConvolutions.ProductObservation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! The scalar version of the all-subspace hypothesis is exactly the surjectivity test on every nonzero subspace. The one-coordinate Euclidean output is converted to ordinary one-dimensional Lebesgue measure by a measure-preserving isometry. -/
noncomputable section
namespace MultiplicativeConvolutions.ScalarProjectionBridge
open Set MeasureTheory Module
open MultiplicativeConvolutions.ActualDifferentialRows MultiplicativeConvolutions.AnalyticActualDifferential
open MultiplicativeConvolutions.EuclideanKernelProjection MultiplicativeConvolutions.CoordinateBallEnergy
variable {I : Type*} [Fintype I]
def line : ℝ→L[ℝ](Fin 1→ℝ):=ContinuousLinearMap.pi (fun _=>ContinuousLinearMap.id ℝ ℝ)
def scalarOut (f : (I→ℝ)→ℝ) (x : I→ℝ):Fin 1→ℝ:=line (f x)
theorem scalar_analytic (f : (I→ℝ)→ℝ) (hf : AnalyticOnNhd ℝ f univ) : AnalyticOnNhd ℝ (scalarOut f) univ:=
  fun x hx=>(line.analyticAt _).comp (hf x hx)
theorem scalar_rank (f : (I→ℝ)→ℝ) (hf : AnalyticOnNhd ℝ f univ)
    (hmax : ∀ V : Submodule ℝ (I→ℝ),V≠⊥ → ∃ x,Function.Surjective (fun v:V=>fderiv ℝ f x v.val)) :
    ∀ U : Submodule ℝ (EuclideanSpace ℝ I),∃ x∈univ,
      finrank ℝ (LinearMap.range ((actual (scalarOut f) x).toLinearMap.domRestrict U))=min 1 (finrank ℝ U) := by
  classical
  intro U
  by_cases hU : U=⊥
  · subst U;refine ⟨0,mem_univ _,?_⟩
    rw [LinearMap.range_domRestrict,Submodule.map_bot,finrank_bot,finrank_bot,Nat.min_zero]
  · let V:=U.map coords.toLinearMap
    have hV : V≠⊥:=by
      intro hh
      apply hU
      apply U.eq_bot_iff.mpr
      intro v hv
      have hv' : coords v∈V:=⟨v,hv,rfl⟩
      rw [hh] at hv'
      have hv0 : coords v=0:=hv'
      exact coords.injective (by rwa [map_zero])
    obtain ⟨x,hx⟩:=hmax V hV
    have hfd : fderiv ℝ (scalarOut f) x=line.comp (fderiv ℝ f x):=
      (line.hasFDerivAt.comp x ((hf x (mem_univ x)).differentiableAt.hasFDerivAt)).fderiv
    have hS : Function.Surjective ((actual (scalarOut f) x).toLinearMap.domRestrict U):=by
      intro y
      obtain ⟨w,hw⟩:=hx (coords y 0)
      obtain ⟨v,hv,he⟩:=w.property
      refine ⟨⟨v,hv⟩,?_⟩
      change coords.symm (fderiv ℝ (scalarOut f) x (coords v))=y
      apply coords.injective
      rw [LinearEquiv.apply_symm_apply,hfd]
      funext j
      change fderiv ℝ f x (coords v)=coords y j
      change fderiv ℝ f x w.val=coords y 0 at hw
      rw [show coords v=w.val from he,hw,Subsingleton.elim j 0]
    refine ⟨x,mem_univ _,?_⟩
    rw [LinearMap.range_eq_top.mpr hS,finrank_top,finrank_euclideanSpace,Fintype.card_fin,min_eq_left]
    exact Nat.succ_le_of_lt (Submodule.one_le_finrank_iff.mpr hU)
omit [Fintype I] in
theorem scalar_ac (μ : Measure (I→ℝ)) (f : (I→ℝ)→ℝ) (hf : Measurable f)
    (h : μ.map (fun x=>eucl (scalarOut f x)) ≪volume) : μ.map f ≪volume := by
  let e:=(OrthonormalBasis.singleton (Fin 1) ℝ).repr
  have hmap : μ.map (fun x=>eucl (scalarOut f x))=(μ.map f).map e:=by
    rw [Measure.map_map e.continuous.measurable hf]
    apply congrArg (fun g=>μ.map g)
    funext x;ext i;exact (OrthonormalBasis.singleton_repr (ι:=Fin 1) (𝕜:=ℝ) (f x) i).symm
  rw [hmap] at h
  have he:=h.map e.symm.continuous.measurable
  have hp : (volume : Measure (EuclideanSpace ℝ (Fin 1))).map e.symm=(volume : Measure ℝ):=(OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm.map_eq
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,hp] at he
  rw [show (⇑e.symm ∘ ⇑e)=id from funext e.symm_apply_apply,Measure.map_id] at he
  exact he
end MultiplicativeConvolutions.ScalarProjectionBridge

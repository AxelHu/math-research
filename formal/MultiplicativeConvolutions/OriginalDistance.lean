import MultiplicativeConvolutions.BareAffineSystem
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Every fixed center, no exceptional set of centers: the actual Euclidean distance to that center has an absolutely continuous law. A null set of radii has null square-image; taking a square root is not incorrectly assumed to have a globally Lipschitz inverse. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalDistance
open MeasureTheory Set
open MultiplicativeConvolutions.BareAffineSystem MultiplicativeConvolutions.ScalarProjectionBridge
open MultiplicativeConvolutions.ScalarEntropyDimension MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.CoordinateBallEnergy
open scoped Classical
variable {I : Type*} [Fintype I]
def squareDistance (c x : I→ℝ):ℝ:=∑ i,(x i-c i)^2
theorem analytic_squareDistance (c : I→ℝ) : AnalyticOnNhd ℝ (squareDistance c) univ:=by
  intro x _
  unfold squareDistance
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (((ContinuousLinearMap.proj i : (I→ℝ)→L[ℝ]ℝ).analyticAt _).sub analyticAt_const).pow 2
theorem actual_derivative (c x v : I→ℝ) :
    fderiv ℝ (squareDistance c) x v=∑ i,2*(x i-c i)*v i:=by
  let D (i : I):=(ContinuousLinearMap.proj i : (I→ℝ)→L[ℝ]ℝ)
  have hd (i : I) : HasFDerivAt (fun y : I→ℝ=>(y i-c i)^2) ((2 • (x i-c i)^(2-1)) • D i) x:=
    (((D i).hasFDerivAt).sub_const (c i)).pow 2
  rw [show fderiv ℝ (squareDistance c) x=∑ i,(2 • (x i-c i)^(2-1)) • D i from (HasFDerivAt.fun_sum (fun i (_ : i∈Finset.univ)=>hd i)).fderiv,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [D,two_mul,smul_eq_mul]
theorem gradients_span (c : I→ℝ) (V : Submodule ℝ (I→ℝ)) (hV : V≠⊥) :
    ∃ x,Function.Surjective (fun v:V=>fderiv ℝ (squareDistance c) x v.val) := by
  obtain ⟨v,hv,hv'⟩ : ∃ v∈V,v≠0:=by
    by_contra! h;exact hV (V.eq_bot_iff.mpr h)
  obtain ⟨i,hi⟩ : ∃ i,v i≠0:=by by_contra! h;exact hv' (funext h)
  let x (j : I):=c j+if j=i then 1/2 else 0
  have hf (w : I→ℝ) : fderiv ℝ (squareDistance c) x w=w i:=by
    rw [actual_derivative]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · norm_num [x]
    · intro j _ hj;simp [x,hj]
  refine ⟨x,fun y=>⟨⟨(y/v i) • v,V.smul_mem _ hv⟩,?_⟩⟩
  exact (hf _).trans (div_mul_cancel₀ _ hi)
theorem squared_is_distance (c x : I→ℝ) : dist (eucl x) (eucl c)^2=squareDistance c x:=by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [squareDistance,Real.dist_eq,sq_abs]
  rfl
theorem distance_of_squared {X : Type*} [MeasurableSpace X] (μ : Measure X) (d : X→ℝ) (hd : Measurable d)
    (h : μ.map (fun x=>d x^2)≪volume) : μ.map d≪volume:=by
  apply Measure.AbsolutelyContinuous.mk
  intro S hm hzero
  have hs : (volume : Measure ℝ) ((fun u : ℝ=>u^2) '' S)=0:=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ((differentiable_id.pow 2).differentiableOn) hzero
  have hm2 : Measurable (fun x=>d x^2):=hd.pow_const 2
  rw [Measure.map_apply hd hm]
  exact measure_mono_null (fun x hx=>⟨d x,hx,rfl⟩ : d ⁻¹' S⊆(fun x=>d x^2) ⁻¹' ((fun u : ℝ=>u^2) '' S))
    (nonpos_iff_eq_zero.mp ((Measure.le_map_apply hm2.aemeasurable _).trans_eq (h hs)))

variable {m : I→ℕ} [∀ i,NeZero (m i)]
    (b s : ∀ i,Fin (m i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
theorem every_fixed_center (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    (hDim : 1<∑ i,lowerDimension (laws b s hs μ i)) (c : I→ℝ) :
    (Measure.pi (laws b s hs μ)).map (fun x=>dist (eucl x) (eucl c))≪volume:=by
  classical
  have hsum : (∑ i,lowerDimension (laws b s hs μ i))≤(Fintype.card I:ℝ):=by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _=> (1:ℝ)) (fun i _=>coded_dimension_le_one (invariantCode _ _ (hs i)) (μ i))
  have hk : 1<Fintype.card I:=by exact_mod_cast hDim.trans_le hsum
  letI : Nonempty I:=Fintype.card_pos_iff.mp (by omega)
  have hF:=analytic_squareDistance c
  obtain ⟨h,_⟩:=bare_analytic b s hs μ hp hn isOpen_univ isPreconnected_univ (scalarOut (squareDistance c)) (scalar_analytic _ hF) hk (scalar_rank _ hF (gradients_span c)) (by simpa using hDim)
  rw [Measure.restrict_univ] at h
  have hAC:=scalar_ac _ _ (continuousOn_univ.mp hF.continuousOn).measurable h
  apply distance_of_squared _ _ ((PiLp.continuous_toLp 2 _).dist continuous_const).measurable
  simpa only [squared_is_distance] using hAC
end MultiplicativeConvolutions.OriginalDistance

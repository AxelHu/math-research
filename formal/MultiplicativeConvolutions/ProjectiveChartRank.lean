import MultiplicativeConvolutions.ProjectiveCharts
import MultiplicativeConvolutions.BareNonAtoms

/-! The radial kernel can be chosen outside every proper subspace even after fixing the chart sign. The full space is surjective by varying only tail coordinates. -/
noncomputable section
namespace MultiplicativeConvolutions.ProjectiveChartRank
open Set Module MeasureTheory
open MultiplicativeConvolutions.EuclideanKernelProjection MultiplicativeConvolutions.AnalyticActualDifferential
open MultiplicativeConvolutions.ProjectiveCharts MultiplicativeConvolutions.CoordinateBallEnergy
open MultiplicativeConvolutions.BareAffineSystem MultiplicativeConvolutions.IntegerGridMarginal
open scoped Classical
variable {q : ℕ}
theorem ray_outside (U : Submodule ℝ (EuclideanSpace ℝ (Fin (q+1)))) (hU : U≠⊤) (σ : ℝ) (hσ : σ≠0) :
    ∃ w : EuclideanSpace ℝ (Fin (q+1)), w∉U ∧ coords w 0=σ:=by
  obtain ⟨w,hw⟩ : ∃ w,w∉U:=by by_contra! ha;exact hU (Submodule.eq_top_iff'.mpr ha)
  let p:=coords.symm (fun _ : Fin (q+1)=>σ)
  have hp : coords p 0=σ:=by simp [p]
  by_cases hpU : p∈U
  · by_cases hw0 : coords w 0=0
    · refine ⟨w+p,?_,by rw [map_add,Pi.add_apply,hw0,hp,zero_add]⟩
      exact fun he=>hw (by simpa using U.sub_mem he hpU)
    · let t:=σ/coords w 0
      have ht : t≠0:=div_ne_zero hσ hw0
      refine ⟨t • w,fun he=>hw ((U.smul_mem_iff ht).mp he),?_⟩
      rw [map_smul,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hw0]
  · exact ⟨p,hpU,hp⟩

theorem chart_rank (c : X q) (σ : ℝ) (hσ : σ≠0) (U : Submodule ℝ (EuclideanSpace ℝ (Fin (q+1)))) :
    ∃ x∈half c σ,finrank ℝ (LinearMap.range ((actual (chart c) x).toLinearMap.domRestrict U))=min q (finrank ℝ U):=by
  by_cases hU : U=⊤
  · subst U
    let x : X q:=c+fun _=>σ
    have hx : x 0-c 0=σ:=by dsimp [x];ring
    refine ⟨x,show 0<σ*(x 0-c 0) from hx.symm ▸ mul_self_pos.mpr hσ,?_⟩
    have sur : Function.Surjective ((actual (chart c) x).toLinearMap.domRestrict ⊤):=by
      intro y
      let v : X q:=Fin.cons 0 (fun j=>σ*coords y j)
      refine ⟨⟨coords.symm v,Submodule.mem_top⟩,?_⟩
      change coords.symm (fderiv ℝ (chart c) x (coords (coords.symm v)))=y
      apply coords.injective
      rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
      funext j
      rw [chart_derivative _ _ _ (hx ▸ hσ),hx]
      simp [v,Fin.cons_zero,Fin.cons_succ]
      field_simp
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_top,finrank_euclideanSpace,finrank_euclideanSpace,Fintype.card_fin,Fintype.card_fin]
    omega
  · obtain ⟨w,hwU,hσw⟩:=ray_outside U hU σ hσ
    let x : X q:=c+coords w
    have hdiff : x-c=coords w:=by dsimp [x];abel
    have hx : x 0-c 0=σ:=by simp only [←hσw,x,Pi.add_apply,add_sub_cancel_left]
    let T:=(actual (chart c) x).toLinearMap.domRestrict U
    have hker : T.ker=⊥:=by
      apply LinearMap.ker_eq_bot'.mpr
      intro z hz
      change coords.symm (fderiv ℝ (chart c) x (coords z.val))=0 at hz
      have hz0 : fderiv ℝ (chart c) x (coords z.val)=0:=coords.symm.injective (by rwa [map_zero])
      have hr:=kernel_ray c x (coords z.val) (hx ▸ hσ) hz0
      let t:=coords z.val 0/(x 0-c 0)
      have hr' : z.val=t • w:=coords.injective (by rw [map_smul];rwa [hdiff] at hr)
      by_cases ht : t=0
      · exact Subtype.ext (by rw [hr',ht,zero_smul];rfl)
      · exact (hwU ((U.smul_mem_iff ht).mp (hr' ▸ z.property))).elim
    refine ⟨x,show 0<σ*(x 0-c 0) from hx.symm ▸ mul_self_pos.mpr hσ,?_⟩
    have hl:=Submodule.finrank_lt hU
    rw [finrank_euclideanSpace,Fintype.card_fin] at hl
    rw [min_eq_right (by omega : finrank ℝ U≤q)]
    exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)

variable [NeZero q] {m : Fin (q+1)→ℕ} [∀ i,NeZero (m i)]
    (b s : ∀ i,Fin (m i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
theorem slope_image (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    (hDim : (q:ℝ)<∑ i,lowerDimension (laws b s hs μ i)) (c : X q) (σ : ℝ) (hσ : σ≠0) :
    ((Measure.pi (laws b s hs μ)).restrict (half c σ)).map (fun x=>eucl (chart c x))≪volume := by
  exact (bare_analytic b s hs μ hp hn (half_open c σ) (half_connected c σ) (chart c) (chart_analytic c σ)
    (by simp) (chart_rank c σ hσ) hDim).1
end MultiplicativeConvolutions.ProjectiveChartRank

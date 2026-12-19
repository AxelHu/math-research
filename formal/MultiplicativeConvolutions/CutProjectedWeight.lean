import MultiplicativeConvolutions.CutCoordinateDeficiency
import MultiplicativeConvolutions.CutKernelDimensions
/-! Losing one dependent coordinate from a finite family costs at most one unit of entropy weight; the exact rank deficiency of its orthogonal projected columns is controlled by their restriction to the hidden plane. -/
noncomputable section
namespace MultiplicativeConvolutions.CutProjectedWeight
open Set Module
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.CutCoordinateDeficiency
open scoped Classical
variable {I : Type*} [Fintype I]
theorem choose_columns (V : Submodule ℝ (E I)) (T : Finset I) :
    ∃ J : Finset I,J⊆T ∧ good V J ∧ finrank ℝ (output V T).range≤J.card:=by
  let f (i : I):=Vᗮ.orthogonalProjection (coordinate i)
  obtain ⟨B,hBT,_,hspan,hlin⟩:=exists_linearIndepOn_extension (linearIndepOn_empty (R:=ℝ) (v:=f)) (empty_subset (T : Set I))
  let J:=B.toFinset
  have hJ : (J : Set I)=B:=Set.coe_toFinset _
  have hIJ : good V J:=by
    change LinearIndepOn ℝ f (J : Set I)
    rwa [hJ]
  have hr : (output V T).range≤Submodule.span ℝ (Set.range (fun i : J=>f i)):=by
    rintro _ ⟨v,rfl⟩
    rw [output_eq]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    have hfix : Set.range (fun i : J=>f i)=f '' B:=by
      rw [←hJ]
      ext y
      constructor
      · rintro ⟨k,rfl⟩;exact ⟨k.val,k.property,rfl⟩
      · rintro ⟨k,hk,rfl⟩;exact ⟨⟨k,hk⟩,rfl⟩
    rw [hfix]
    exact hspan ⟨i.val,i.property,rfl⟩
  refine ⟨J,fun i hi=>hBT ((Set.mem_toFinset).mp hi),hIJ,?_⟩
  rw [←Fintype.card_coe,←finrank_span_eq_card (show LinearIndependent ℝ (fun i : J=>f i) from hIJ)]
  exact Submodule.finrank_mono hr
theorem weight_and_rank (V : Submodule ℝ (E I)) (T : Finset I) (w : I→ℝ) (hw : ∀ i,w i≤1) :
    weight w T≤L w V+finrank ℝ ((restriction T).domRestrict V).range:=by
  obtain ⟨J,hJT,hJ,hr⟩:=choose_columns V T
  have hsum : weight w (T\J)+weight w J=weight w T:=Finset.sum_sdiff hJT
  have hcard : (T\J).card≤finrank ℝ ((restriction T).domRestrict V).range:=by
    have h:=deficiency V T
    have hs:=(Finset.card_sdiff_add_card_eq_card hJT)
    omega
  have hweight : weight w (T\J)≤((T\J).card:ℝ):=by
    simpa only [weight,Finset.sum_const,nsmul_eq_mul,mul_one] using (Finset.sum_le_sum (s:=T\J) (g:=fun _=>(1:ℝ)) (fun i _=>hw i))
  have h' : ((T\J).card:ℝ)≤finrank ℝ ((restriction T).domRestrict V).range:=by exact_mod_cast hcard
  linarith only [hsum,hweight,h',weight_le w V J hJ]
end MultiplicativeConvolutions.CutProjectedWeight

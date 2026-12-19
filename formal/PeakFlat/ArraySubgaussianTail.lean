import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Uniform vector Hoeffding bounds for the actual product of independent
prefix coordinates (and also for the original independent input copies). -/
noncomputable section
namespace PeakFlat.ArraySubgaussianTail
open MeasureTheory Measure ProbabilityTheory Set Finset Module
open scoped RealInnerProductSpace NNReal

variable {I W : Type*} [Fintype I] [Nonempty I]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem norm_le_sum_abs_coordinates {F : Type*} [Fintype F]
    (b : OrthonormalBasis F ℝ W) (x : W) : ‖x‖≤∑ j,|inner ℝ (b j) x| := by
  calc
    _ = ‖∑ j,inner ℝ (b j) x • b j‖ := congrArg norm (b.sum_repr' x).symm
    _ ≤ ∑ j,‖inner ℝ (b j) x • b j‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul,b.norm_eq_one,mul_one,Real.norm_eq_abs]

theorem vector_sum_subgaussian
    {X : I→Type*} [∀ i,MeasurableSpace (X i)]
    (μ : ∀ i,Measure (X i)) [∀ i,IsProbabilityMeasure (μ i)]
    [MeasurableSpace W] [BorelSpace W] [Nontrivial W]
    (f : ∀ i,X i→W) (hf : ∀ i,Measurable (f i))
    (Q : ℝ≥0)
    (hBound : ∀ i,∀ᵐ x ∂μ i,‖f i x‖≤(Q:ℝ)/Real.sqrt (Fintype.card I))
    (hCenter : ∀ i (v : W), (∫ x, inner ℝ v (f i x) ∂μ i)=0)
    {r : ℝ} (hr : 0≤r) :
    (Measure.pi μ).real {x : ∀ i,X i | r≤‖∑ i,f i (x i)‖} ≤
      (2:ℝ)*finrank ℝ W*Real.exp (-(r/(finrank ℝ W : ℝ))^2/(2*(Q:ℝ)^2)) := by
  let d := finrank ℝ W
  let N := Fintype.card I
  let Q' : ℝ≥0 := Q / (Real.sqrt (N:ℝ)).toNNReal
  let u := r/(d:ℝ)
  let b := stdOrthonormalBasis ℝ W
  have hd : 0<(d:ℝ) := by exact_mod_cast finrank_pos (R:=ℝ) (M:=W)
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hN
  have hu : 0≤u := div_nonneg hr hd.le
  have hQ' : (Q':ℝ) = (Q:ℝ)/Real.sqrt (N:ℝ) := by
    rw [NNReal.coe_div,Real.coe_toNNReal _ hs.le]
  have hParam : ∑ _ : I, Q'^2 = Q^2 := by
    apply NNReal.eq
    push_cast
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hQ',div_pow,Real.sq_sqrt hN.le]
    change (N:ℝ)*((Q:ℝ)^2/(N:ℝ))=(Q:ℝ)^2
    field_simp
  have hTail (v : W) (hv : ‖v‖=1) :
      (Measure.pi μ).real {x : ∀ i,X i | u ≤ inner ℝ v (∑ i,f i (x i))} ≤
        Real.exp (-u^2/(2*(Q:ℝ)^2)) := by
    let g (i : I) (x : X i) := inner ℝ v (f i x)
    have hg (i : I) : Measurable (g i) := (continuous_const.inner continuous_id).measurable.comp (hf i)
    have hInd := iIndepFun_pi (μ:=μ) (X:=g) (fun i=>(hg i).aemeasurable)
    have hSub (i : I) : HasSubgaussianMGF (g i) (Q'^2) (μ i) := by
      have H : ∀ᵐ x ∂μ i,g i x∈Icc (-(Q':ℝ)) (Q':ℝ) := by
        filter_upwards [hBound i] with x hx
        apply abs_le.mp
        exact (abs_real_inner_le_norm _ _).trans (by rw [hv,one_mul,hQ']; exact hx)
      have G := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hg i).aemeasurable H (hCenter i v)
      have hq : ‖(Q':ℝ) - -(Q':ℝ)‖₊ / 2 = Q' := by
        apply NNReal.eq
        rw [NNReal.coe_div,coe_nnnorm,Real.norm_eq_abs,sub_neg_eq_add]
        have hpos : 0 ≤ (Q':ℝ)+(Q':ℝ) := by positivity
        rw [abs_of_nonneg hpos]
        norm_num
      rwa [hq] at G
    have hP (i : I) : HasSubgaussianMGF (fun x : ∀ i,X i=>g i (x i)) (Q'^2) (Measure.pi μ) := by
      change HasSubgaussianMGF (g i ∘ Function.eval i) (Q'^2) (Measure.pi μ)
      apply HasSubgaussianMGF.of_map (Y:=Function.eval i) (measurable_pi_apply i).aemeasurable
      rw [(measurePreserving_eval μ i).map_eq]
      exact hSub i
    have hT := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s:=(univ : Finset I)) hInd
      (fun i _=>hP i) hu
    rw [hParam] at hT
    simpa only [inner_sum,g,NNReal.coe_pow] using hT
  let F (j : Fin d) : Set (∀ i,X i) :=
    {x|u ≤ inner ℝ (b j) (∑ i,f i (x i))} ∪ {x|u ≤ inner ℝ (-b j) (∑ i,f i (x i))}
  have hCover : {x : ∀ i,X i | r≤‖∑ i,f i (x i)‖} ⊆ ⋃ j,F j := by
    intro x hx
    by_contra hn
    have hCoord (j : Fin d) : |inner ℝ (b j) (∑ i,f i (x i))|<u := by
      have H : x ∉ F j := fun H=>hn (mem_iUnion.mpr ⟨j,H⟩)
      simp only [F,Set.mem_union,Set.mem_setOf_eq,not_or] at H
      exact abs_lt.mpr ⟨by simpa [inner_neg_left,neg_lt] using lt_of_not_ge H.2,lt_of_not_ge H.1⟩
    have hsum : ∑ j : Fin d,|inner ℝ (b j) (∑ i,f i (x i))| < ∑ _ : Fin d,u :=
      Finset.sum_lt_sum_of_nonempty (by
        have : 0<d := by exact_mod_cast hd
        exact ⟨⟨0,this⟩,mem_univ _⟩) (fun j _=>hCoord j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have he : (d:ℝ)*u=r := by dsimp only [u]; field_simp
    rw [he] at hsum
    exact (not_lt_of_ge hx) ((norm_le_sum_abs_coordinates b _).trans_lt hsum)
  calc
    _ ≤ (Measure.pi μ).real (⋃ j,F j) := measureReal_mono hCover
    _ ≤ ∑ j,(Measure.pi μ).real (F j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin d,2*Real.exp (-u^2/(2*(Q:ℝ)^2)) := Finset.sum_le_sum fun j _=>by
      refine (measureReal_union_le _ _).trans ?_
      have h₁ := hTail (b j) (b.norm_eq_one j)
      have h₂ := hTail (-b j) (by simp only [norm_neg,b.norm_eq_one])
      linarith only [h₁,h₂]
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,u,d]; ring

#print axioms vector_sum_subgaussian
end PeakFlat.ArraySubgaussianTail

import ProductFibres.LocalRankKernel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! A genuine local constant-rank fibre. The inverse-function chart
keeps the free variable and the selected output coordinates.
If their derivative detects the whole differential, the unselected
coordinates are constant along the fibre as well. -/
noncomputable section
namespace ProductFibres.ConstantRankFiber
open Set Filter Topology Metric Module
open scoped Topology

variable {P E Y Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [Nontrivial P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

omit [CompleteSpace Q] in
theorem not_injOn_of_projected_chart
    (f : P×E→Y) (L : Y→L[ℝ] Q) (x₀ : P×E) (S : Set (P×E))
    (hS : S∈𝓝 x₀) (hf : ContDiffAt ℝ 1 f x₀)
    (M : (P×E) ≃L[ℝ] (P×Q))
    (hM : HasFDerivAt (fun x : P×E=>(x.1,L (f x))) (M : (P×E)→L[ℝ](P×Q)) x₀)
    (hKer : ∀ᶠ x in 𝓝 x₀,∀ v : P×E,L (fderiv ℝ f x v)=0 → fderiv ℝ f x v=0) :
    ¬Set.InjOn f S := by
  intro hInj
  let H (x : P×E) := (x.1,L (f x))
  have hHd : ContDiffAt ℝ 1 H x₀ :=
    contDiff_fst.contDiffAt.prodMk (L.contDiff.contDiffAt.comp x₀ hf)
  let ψ := hHd.localInverse hM (by norm_num)
  have hψ : ContDiffAt ℝ 1 ψ (H x₀) := hHd.to_localInverse hM (by norm_num)
  have hψ0 : ψ (H x₀)=x₀ := hHd.localInverse_apply_image hM (by norm_num)
  have hRight : ∀ᶠ z in 𝓝 (H x₀),H (ψ z)=z :=
    (hHd.hasStrictFDerivAt' hM (by norm_num)).eventually_right_inverse
  let J (u : P) := (u,L (f x₀))
  let Γ (u : P) := ψ (J u)
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hΓ : ContinuousAt Γ x₀.1 := (show ContinuousAt ψ (J x₀.1) from hψ.continuousAt).comp hJ.continuousAt
  have hΓ0 : Γ x₀.1=x₀ := hψ0
  have hΓt : Tendsto Γ (𝓝 x₀.1) (𝓝 x₀) := by simpa only [hΓ0] using hΓ.tendsto
  have hEq : ∀ᶠ u in 𝓝 x₀.1,(Γ u).1=u ∧ L (f (Γ u))=L (f x₀) := by
    have F := hJ.continuousAt.tendsto.eventually hRight
    refine F.mono (fun u h=>?_ )
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have hDiffer : ∀ᶠ u in 𝓝 x₀.1,DifferentiableAt ℝ Γ u := by
    have hd := hψ.eventually (by norm_num)
    refine (hJ.continuousAt.tendsto.eventually hd).mono (fun u h=>?_ )
    exact (h.differentiableAt (by norm_num)).comp u
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hSX : ∀ᶠ x in 𝓝 x₀,x∈S := hS
  have hFnear : ∀ᶠ u in 𝓝 x₀.1,DifferentiableAt ℝ f (Γ u) :=
    hΓt.eventually ((hf.eventually (by norm_num)).mono (fun _ hg=>hg.differentiableAt (by norm_num)))
  have ha := (hEq.and (hDiffer.and hFnear)).and (hΓt.eventually (hSX.and hKer))
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp ha
  let B := ball x₀.1 ε
  have hB0 : x₀.1∈B := mem_ball_self hε
  have hAll (u : P) (hu : u∈B) := hB hu
  let F := f ∘ Γ
  have hFD (u : P) (hu : u∈B) : DifferentiableAt ℝ F u :=
    (hAll u hu).1.2.2.comp u (hAll u hu).1.2.1
  have hD0 (u : P) (hu : u∈B) : fderiv ℝ F u=0 := by
    let D := fderiv ℝ f (Γ u)
    let G := fderiv ℝ Γ u
    have dF : HasFDerivAt F (D.comp G) u :=
      (hAll u hu).1.2.2.hasFDerivAt.comp u (hAll u hu).1.2.1.hasFDerivAt
    have hL := L.hasFDerivAt.comp u dF
    have hConst : HasFDerivAt (fun _ : P=>L (f x₀)) 0 u := hasFDerivAt_const (𝕜:=ℝ) (L (f x₀)) u
    have e : (fun v=>L (F v)) =ᶠ[𝓝 u] (fun _=>L (f x₀)) := by
      filter_upwards [isOpen_ball.mem_nhds hu] with v hv
      exact (hAll v hv).1.1.2
    have he := ((hConst.congr_of_eventuallyEq e)).unique hL
    rw [dF.fderiv]
    ext v
    have hz : L (D (G v))=0 := by
      have e' := congrArg (fun A : P→L[ℝ] Q=>A v) he
      exact e'.symm
    exact (hAll u hu).2.2 (G v) hz
  have hConst : B.EqOn F (fun _=>F x₀.1) :=
    isOpen_ball.eqOn_of_fderiv_eq (convex_ball x₀.1 ε).isPreconnected
    (fun u hu=>(hFD u hu).differentiableWithinAt) (differentiableOn_const (F x₀.1))
    (fun u hu=>by rw [hD0 u hu]; exact (hasFDerivAt_const (𝕜:=ℝ) (F x₀.1) u).fderiv.symm) hB0 rfl
  obtain ⟨v,hv⟩ := exists_ne (0:P)
  let d := (ε/(2*‖v‖)) • v
  have hvp : 0<‖v‖ := norm_pos_iff.mpr hv
  have hd : d≠0 := smul_ne_zero (div_ne_zero hε.ne' (by positivity)) hv
  have hdB : x₀.1+d∈B := by
    change dist (x₀.1+d) x₀.1<ε
    rw [dist_eq_norm,add_sub_cancel_left]
    dsimp only [d]
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    calc
      _ = ε/2 := by field_simp
      _ < _ := half_lt_self hε
  have hSame : Γ (x₀.1+d)=Γ x₀.1 :=
    hInj (hAll _ hdB).2.1 (hAll _ hB0).2.1 (hConst hdB)
  have e1 := congrArg Prod.fst hSame
  rw [(hAll _ hdB).1.1.1,(hAll _ hB0).1.1.1] at e1
  exact hd (add_left_cancel (e1.trans (add_zero _).symm))

theorem eventually_surjective_fderiv_of_invertible
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (H : X→Z) (x₀ : X) (hH : ContDiffAt ℝ 1 H x₀) (B : X≃L[ℝ] Z)
    (hB : HasFDerivAt H (B:X→L[ℝ] Z) x₀) :
    ∀ᶠ x in 𝓝 x₀,Function.Surjective (fderiv ℝ H x) := by
  let hHd : ContDiffAt ℝ 1 H x₀ := hH
  let ψ := hHd.localInverse hB (by norm_num)
  have hψ := hHd.to_localInverse hB (by norm_num)
  have hRight : ∀ᶠ z in 𝓝 (H x₀),H (ψ z)=z :=
    (hHd.hasStrictFDerivAt' hB (by norm_num)).eventually_right_inverse
  have hLeft : ∀ᶠ x in 𝓝 x₀,ψ (H x)=x :=
    (hHd.hasStrictFDerivAt' hB (by norm_num)).eventually_left_inverse
  have hψd : ∀ᶠ z in 𝓝 (H x₀),DifferentiableAt ℝ ψ z :=
    (hψ.eventually (by norm_num)).mono (fun _ h=>h.differentiableAt (by norm_num))
  obtain ⟨S,hS,hOpen,hMem⟩ := _root_.mem_nhds_iff.mp (hRight.and hψd)
  have Hs : ∀ᶠ x in 𝓝 x₀,H x∈S :=
    hH.continuousAt (hOpen.mem_nhds hMem)
  have hHnear : ∀ᶠ x in 𝓝 x₀,DifferentiableAt ℝ H x :=
    (hH.eventually (by norm_num)).mono (fun _ h=>h.differentiableAt (by norm_num))
  filter_upwards [Hs,hLeft,hHnear] with x hx he hd
  have hE : (fun z=>H (ψ z)) =ᶠ[𝓝 (H x)] id :=
    (show ∀ᶠ z in 𝓝 (H x),z∈S from hOpen.mem_nhds hx).mono (fun z hz=>(hS hz).1)
  have dψ := (hS hx).2.hasFDerivAt
  have hd' : DifferentiableAt ℝ H (ψ (H x)) := he.symm ▸ hd
  have dH := hd'.hasFDerivAt
  have D := (dH.comp (H x) dψ).congr_of_eventuallyEq hE.symm
  have Eq := D.unique (hasFDerivAt_id (H x))
  rw [he] at Eq
  intro y
  exact ⟨fderiv ℝ ψ (H x) y,congrArg (fun L : Z→L[ℝ] Z=>L y) Eq⟩

section Finite
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Q]

omit [CompleteSpace P] [Nontrivial P] [CompleteSpace E] [CompleteSpace Q] [FiniteDimensional ℝ Q] in
theorem projected_chart_invertible
    (A : P×E→L[ℝ] Q) (B : E≃L[ℝ] Q)
    (hB : ∀ e,A (0,e)=B e) :
    ∃ M : (P×E)≃L[ℝ](P×Q),∀ x,M x=(x.1,A x) := by
  let D := (ContinuousLinearMap.fst ℝ P E).prod A
  have e (p : P) (e : E) : A (p,e)=A (p,0)+B e := by
    conv_lhs => rw [show (p,e)=(p,0)+(0,e) by simp]
    rw [map_add,hB]
  have hI : Function.Injective D := by
    rintro ⟨p,x⟩ ⟨q,y⟩ H
    have e₁ : p=q := congrArg Prod.fst H
    subst q
    have e₂ : A (p,x)=A (p,y) := congrArg Prod.snd H
    have H₂ : A (p,0)+B x=A (p,0)+B y := (e p x).symm.trans (e₂.trans (e p y))
    exact Prod.ext rfl (B.injective (add_left_cancel H₂))
  have hS : Function.Surjective D := by
    rintro ⟨p,q⟩
    refine ⟨(p,B.symm (q-A (p,0))),Prod.ext rfl ?_⟩
    change A (p,B.symm (q-A (p,0)))=q
    rw [e,B.apply_symm_apply]
    abel
  let M := (LinearEquiv.ofBijective D.toLinearMap ⟨hI,hS⟩).toContinuousLinearEquiv
  exact ⟨M,fun _=>rfl⟩

omit [FiniteDimensional ℝ Y] [CompleteSpace Q] [CompleteSpace P] [CompleteSpace E] in
theorem not_injOn_of_constant_rank
    (f : P×E→Y) (L : Y→L[ℝ] Q) (x₀ : P×E) (S : Set (P×E))
    (hS : S∈𝓝 x₀) (hf : ContDiffAt ℝ 1 f x₀) (B : E≃L[ℝ] Q)
    (hB : ∀ e,L (fderiv ℝ f x₀ (0,e))=B e)
    (hRank : ∀ᶠ x in 𝓝 x₀,finrank ℝ (fderiv ℝ f x).range≤finrank ℝ Q) :
    ¬Set.InjOn f S := by
  letI : CompleteSpace P := FiniteDimensional.complete ℝ P
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨M,hM⟩ := projected_chart_invertible (L.comp (fderiv ℝ f x₀)) B hB
  have hD := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hH : HasFDerivAt (fun x : P×E=>(x.1,L (f x))) (M : (P×E)→L[ℝ](P×Q)) x₀ := by
    have e : (M : (P×E)→L[ℝ](P×Q)) =
        (ContinuousLinearMap.fst ℝ P E).prod (L.comp (fderiv ℝ f x₀)) := by
      exact ContinuousLinearMap.ext hM
    rw [e]
    exact (hasFDerivAt_fst (p:=x₀)).prodMk (L.hasFDerivAt.comp x₀ hD)
  let H (x : P×E) := (x.1,L (f x))
  have hHc : ContDiffAt ℝ 1 H x₀ :=
    contDiff_fst.contDiffAt.prodMk (L.contDiff.contDiffAt.comp x₀ hf)
  have hSurj := eventually_surjective_fderiv_of_invertible H x₀ hHc M hH
  have hDAll : ∀ᶠ x in 𝓝 x₀,fderiv ℝ H x =
      (ContinuousLinearMap.fst ℝ P E).prod (L.comp (fderiv ℝ f x)) := by
    filter_upwards [hf.eventually (by norm_num)] with x hd
    exact ((hasFDerivAt_fst (p:=x)).prodMk (L.hasFDerivAt.comp x
      (hd.differentiableAt (by norm_num)).hasFDerivAt)).fderiv
  refine not_injOn_of_projected_chart f L x₀ S hS hf M hH ?_
  filter_upwards [hRank,hSurj,hDAll] with x hx hSx hd v hv
  have hL : Function.Surjective (L.comp (fderiv ℝ f x)) := by
    rw [hd] at hSx
    intro q
    obtain ⟨y,hy⟩ := hSx (0,q)
    exact ⟨y,congrArg Prod.snd hy⟩
  change v∈(fderiv ℝ f x).ker
  rw [← LocalRankKernel.ker_comp_eq_ker_of_surjective_rank _ L hL hx]
  exact hv

#print axioms not_injOn_of_constant_rank
end Finite
#print axioms not_injOn_of_projected_chart
end ProductFibres.ConstantRankFiber

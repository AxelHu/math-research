import CutOverlaps.PairCurveFacts

/-! Real multipliers with no homothetic coordinate give a bounded
model. Its distinguished generator may be prescribed in advance. -/

noncomputable section
open Set Function RealMultipliers
namespace CutOverlaps.Curve

variable {A : Type*} [Finite A] {Ω : Set ℂ} {f : A → ℂ → ℂ}
    (F : OpenFamily Ω f)

include F in
theorem normalized (R : AllReal Ω f) (nh : ¬ConjugateHomothetic Ω (range f)) (i : A) :
    ∃ (U : Set ℂ) (H k : ℂ → ℂ), Chart Ω U H k ∧
      ∃ m : Model U (conjugate H k f), m.ref = i := by
  obtain ⟨p,hp,fix⟩ := (F.fixed_point [i] (List.cons_ne_nil _ _)).1.exists
  obtain ⟨h,an,inj,bd,center,_,rule,curve⟩ :=
    F.linearized_curve R nh [i] (List.cons_ne_nil _ _) hp fix
  obtain ⟨Γ,d,E,live,inside,closed,_,inv,nz,finite,line⟩ := curve
  have meets : p ∈ Γ := fixed_curve F live inside closed i (inv _ (mem_range_self i)) hp fix
  let H := fun z => d * h z
  have analytic : AnalyticOnNhd ℂ H Ω := fun _ hz => analyticAt_const.mul (an _ hz)
  have one : InjOn H Ω := fun _ hx _ hy eq => inj hx hy (mul_left_cancel₀ nz eq)
  have C := OpenFamily.chart F.op analytic one
  have bounded : Bornology.IsBounded (H '' Ω) := by
    have compact := bd.isCompact_closure.image (show Continuous (fun z : ℂ => d*z) by fun_prop)
    refine compact.isBounded.subset ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨h z,subset_closure (mem_image_of_mem h hz),rfl⟩
  have G := F.bounded_family C bounded
  have img : H '' Γ = Complex.ofReal '' E := by
    change ((fun z => d*z) ∘ h) '' Γ = _
    rw [image_comp,line,←image_comp]
    apply image_congr
    intro t _
    exact mul_div_cancel₀ _ nz
  have origin : (0:ℝ) ∈ E := by
    have hit : (0:ℂ) ∈ Complex.ofReal '' E := by
      rw [←img]
      exact ⟨p,meets,show H p = 0 by simp [H,center]⟩
    obtain ⟨t,ht,zero⟩ := hit
    rwa [←Complex.ofReal_eq_zero.mp zero]
  have real := R [i] (List.cons_ne_nil _ _) p hp fix
  have size := (F.fixed_point [i] (List.cons_ne_nil _ _)).2 p hp fix
  refine ⟨_,_,_,C,⟨open_family G,bounded,E,intervals_open finite,origin,?_,?_,?_,
    i,(deriv (word f [i]) p).re,?_,?_,nonlinear F R nh C⟩,rfl⟩
  · rw [←img]
    exact image_mono inside
  · rw [←img]
    exact image_closed C inside closed
  · rw [←img]
    rintro j _ ⟨z,hz,rfl⟩
    exact ⟨_,inv _ (mem_range_self j) hz,(F.words C [j] (inside hz)).symm⟩
  · rw [←Real.norm_eq_abs,←Complex.norm_real,ofReal_re_of_im real]
    exact size
  rintro _ ⟨z,hz,rfl⟩
  rw [ofReal_re_of_im real]
  refine (F.words C [i] hz).trans ?_
  unfold H
  rw [rule z hz,mul_left_comm]

end CutOverlaps.Curve

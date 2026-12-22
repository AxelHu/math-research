import CutOverlaps.PairAxisScale
import CutOverlaps.PairOpenClassification
import CutOverlaps.PairCurveFacts

/-! If the centres of the signed homotheties lie on one line,
place one of them at 1/2 and fit the translations to [0,1].
Only the midpoint needs to belong to the coordinate image. -/

noncomputable section
open Set Function RealMultipliers
namespace CutOverlaps.Curve

variable {A : Type*} [Finite A] {Ω : Set ℂ} {f : A → ℂ → ℂ}

theorem axis_normalized (F : OpenFamily Ω f) (r : RealModel Ω f)
    (curve : InvariantCurve Ω (range f)) (i : A) :
    ∃ (U : Set ℂ) (H k : ℂ → ℂ), Chart Ω U H k ∧
      Nonempty (AxisModel U (conjugate H k f)) := by
  obtain ⟨d,nz,real⟩ := r.line_of_curve F i curve
  let c := fun j => (d*(r.centres j-r.centres i)).re
  let t := fun j => (1-r.a j)*c j
  obtain ⟨s,pos,inv⟩ := rescale r.a t (fun j => (r.size j).2)
  let b := fun j => s*t j + (1-r.a j)/2
  let L := fun z : ℂ => (s:ℂ)*(d*(z-r.centres i))+((1/2:ℝ):ℂ)
  let H := fun z => L (r.h z)
  have hol : AnalyticOnNhd ℂ H Ω :=
    (analyticOnNhd_const.mul
      (analyticOnNhd_const.mul (r.chart.hol.sub analyticOnNhd_const))).add analyticOnNhd_const
  have inj : InjOn H Ω := by
    intro x hx y hy eq
    unfold H L at eq
    have same := mul_left_cancel₀ nz
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne') (add_right_cancel eq))
    exact r.chart.left.injOn hx hy (sub_left_inj.mp same)
  have C := OpenFamily.chart F.op hol inj
  have bounded : Bornology.IsBounded (H '' Ω) := by
    have compact := r.bounded.isCompact_closure.image
      (show Continuous L by unfold L; fun_prop)
    refine compact.isBounded.subset ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,subset_closure (r.chart.forward hz),rfl⟩
  have G := F.bounded_family C bounded
  refine ⟨_,_,_,C,⟨⟨open_family G,r.a,b,r.size,?_,?_,inv⟩⟩⟩
  · exact ⟨r.p i,r.inside i,by simp [H,L,RealModel.centres]⟩
  rintro j _ ⟨z,hz,rfl⟩
  have eq : conjugate H (invFunOn H Ω) f j (H z) = H (f j z) := F.words C [j] hz
  have axis : (c j:ℂ) = d*(r.centres j-r.centres i) := ofReal_re_of_im (real j)
  rw [eq]
  unfold H L b t
  rw [r.action j z hz]
  push_cast
  rw [axis]
  unfold RealModel.centres
  ring

end CutOverlaps.Curve
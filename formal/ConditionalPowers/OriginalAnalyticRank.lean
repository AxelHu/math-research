import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
namespace ConditionalPowers.OriginalAnalyticRank
variable {Z X Y:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
/-- The only measure-specific premise is the cited zero-set nullity for
nontrivial scalar analytic functions. A full-rank minor or its almost-
everywhere nonvanishing is not an input: compress the family to the
range attained at the witness, where the resulting determinant is one. -/
theorem maximal (μ:Measure Z) (A:Set Z) (zero:∀ f:Z→ℝ,AnalyticOnNhd ℝ f A →
      (∃ z∈A,f z≠0) → ∀ᵐ x ∂μ.restrict A,f x≠0)
    (J:Z→X→L[ℝ]Y) (an:AnalyticOnNhd ℝ J A) (z:Z) (hz:z∈A):
    ∀ᵐ x ∂μ.restrict A,Module.finrank ℝ (J z).range≤Module.finrank ℝ (J x).range:=by
  classical
  let W:Submodule ℝ Y:=(J z).range
  obtain ⟨I,hi⟩:∃ I:W→ₗ[ℝ]X,(J z).toLinearMap.rangeRestrict.comp I=LinearMap.id:=
    (J z).toLinearMap.rangeRestrict.exists_rightInverse_of_surjective (J z).toLinearMap.range_rangeRestrict
  obtain ⟨P,hp⟩:=W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let E:=fun x=>P.comp ((J x).toLinearMap.comp I)
  have eid:E z=LinearMap.id:=by
    apply LinearMap.ext;intro w;change P (J z (I w))=w
    have e:J z (I w)=W.subtype w:=congrArg Subtype.val (LinearMap.congr_fun hi w)
    rw [e];exact LinearMap.congr_fun hp w
  let f:=fun x=>(E x).det
  have hdet:AnalyticOnNhd ℝ f A:=by
    let b:=Module.finBasis ℝ W
    intro x hx
    have entry (i j:Fin (Module.finrank ℝ W)):AnalyticAt ℝ (fun x=>LinearMap.toMatrix b b (E x) i j) x:=by
      let ℓ: Y→L[ℝ]ℝ:=((b.coord i).comp P).toContinuousLinearMap
      let ev:=(ContinuousLinearMap.apply ℝ Y) (I (b j))
      simp only [LinearMap.toMatrix_apply]
      exact (ℓ.analyticAt _).comp ((ev.analyticAt _).comp (an x hx))
    have eq (u:Z):f u=∑ σ:Equiv.Perm (Fin (Module.finrank ℝ W)),((Equiv.Perm.sign σ:ℤ):ℝ)*∏ i,LinearMap.toMatrix b b (E u) (σ i) i:=by
      rw [←Matrix.det_apply',LinearMap.det_toMatrix]
    change AnalyticAt ℝ f x
    rw [funext eq]
    exact Finset.analyticAt_fun_sum _ fun σ _=>analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _=>entry (σ i) i)
  have hz':f z≠0:=by simp [f,eid]
  filter_upwards [zero f hdet ⟨z,hz,hz'⟩] with x hx
  have inj:Injective (E x):=LinearMap.ker_eq_bot.mp (not_not.mp (mt (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr) hx))
  let q:W→ₗ[ℝ](J x).range:=(J x).toLinearMap.rangeRestrict.comp I
  have qi:Injective q:=fun w w' h=>inj (congrArg (fun v:(J x).range=>P (v:Y)) h)
  exact LinearMap.finrank_le_finrank_of_injective qi
#print axioms maximal
end ConditionalPowers.OriginalAnalyticRank

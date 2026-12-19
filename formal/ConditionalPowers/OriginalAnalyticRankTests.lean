import ConditionalPowers.OriginalAnalyticRank
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.Nat.Lattice
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
namespace ConditionalPowers.OriginalAnalyticRankTests
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
def rankOn (F:X→Y) (V:Submodule ℝ X) (x:X):ℕ:=Module.finrank ℝ (((fderiv ℝ F x).comp V.subtypeL).range)
/-- Every test space attains its actual maximal differential rank, and
these ranks are attained simultaneously almost surely on a countable
family, even if each witness in the first step is a different point.
The original scalar analytic zero-set theorem is the only nullity input. -/
theorem simultaneous {ι:Type*} [Countable ι] (μ:Measure X) (O:Set X) (hO:IsOpen O) (hne:O.Nonempty)
    (zero:∀ f:X→ℝ,AnalyticOnNhd ℝ f O → (∃ z∈O,f z≠0) → ∀ᵐ x ∂μ.restrict O,f x≠0)
    (F:X→Y) (an:AnalyticOnNhd ℝ F O) (V:ι→Submodule ℝ X):
    ∃ maximum:ι→ℕ,(∀ i,(∃ z∈O,rankOn F (V i) z=maximum i) ∧ ∀ z∈O,rankOn F (V i) z≤maximum i) ∧
      ∀ᵐ x ∂μ.restrict O,∀ i,rankOn F (V i) x=maximum i:=by
  classical
  let r:=fun i=>rankOn F (V i)
  let S:=fun i=>r i '' O
  have bound (i:ι):BddAbove (S i):=⟨Module.finrank ℝ Y,by rintro _ ⟨x,_,rfl⟩;exact Submodule.finrank_le _⟩
  let m:=fun i=>sSup (S i)
  have hit (i:ι):∃ z∈O,r i z=m i:=Nat.sSup_mem (hne.image _) (bound i)
  have upper (i:ι) (z:X) (hz:z∈O):r i z≤m i:=le_csSup (bound i) ⟨z,hz,rfl⟩
  refine ⟨m,fun i=>⟨hit i,upper i⟩,ae_all_iff.mpr ?_⟩;intro i
  obtain ⟨z,hz,eq⟩:=hit i
  letI : NormedAddCommGroup ((V i)→L[ℝ]Y):=ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ ((V i)→L[ℝ]Y):=ContinuousLinearMap.toNormedSpace
  let J:X→((V i)→L[ℝ]Y):=fun x:X=>(fderiv ℝ F x).comp (V i).subtypeL
  let pre:=(ContinuousLinearMap.compL ℝ (V i) X Y).flip (V i).subtypeL
  have aJ:AnalyticOnNhd ℝ J O:=fun x hx=>(pre.analyticAt _).comp (an.fderiv_of_isOpen hO x hx)
  have ae:=OriginalAnalyticRank.maximal μ O zero J aJ z hz
  filter_upwards [ae,ae_restrict_mem hO.measurableSet] with x xl hx
  exact le_antisymm (upper i x hx) (eq ▸ xl)
#print axioms simultaneous
end ConditionalPowers.OriginalAnalyticRankTests

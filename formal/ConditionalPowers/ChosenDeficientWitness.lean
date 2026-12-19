import ConditionalPowers.ActualWitnessMiss
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace ConditionalPowers.ChosenDeficientWitness
variable {X U D:Type*} [MeasurableSpace X]

/-- A deficient node is defined by the *full* doubly conditioned
terminal law. An ordinary child passes if some terminal address actually
through that child, in that cell and node, satisfies the chosen test.
This gives the required miss budget under the full cell law and never
requires a lower bound on the cell or parent mass. -/
theorem choose (μ:Measure X) [IsProbabilityMeasure μ] (B C:Set X) (hB:MeasurableSet B) (hC:MeasurableSet C)
    (child:X→U) (S:D→Set X) (hm:∀ d,MeasurableSet (S d)) :
    let ν:=ProbabilityTheory.cond μ B
    let θ:=ProbabilityTheory.cond ν C
    let deficient:=∃ d:D,(3/4:ℝ)<θ.real (S d)
    ∃ act:Bool,∃ miss:U→Bool, (act=true ↔ deficient) ∧
      (act=false → ∀ j,miss j=false) ∧
      (act=true → ∃ d:D, (3/4:ℝ)<θ.real (S d) ∧
        (∀ j,miss j=false ↔ ∃ z∈B,z∈C ∧ child z=j ∧ z∈S d) ∧
        ν.real (C∩{x|miss (child x)=true})≤(1/4:ℝ)*ν.real C) := by
  classical
  intro ν θ deficient
  by_cases h:deficient
  · obtain ⟨d,hd⟩:=h
    let pass:=fun j=>∃ z∈B,z∈C ∧ child z=j ∧ z∈S d
    let miss:=fun j=>decide (¬pass j)
    have Eq (A:Set X):ν.real (B∩A)=ν.real A:=congrArg ENNReal.toReal (ProbabilityTheory.cond_inter_self hB A μ)
    have e:=congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter hC (S d) ν)
    rw [ENNReal.toReal_mul] at e
    change θ.real (S d)*ν.real C=ν.real (C∩S d) at e
    refine ⟨true,miss,⟨fun _=>⟨d,hd⟩,fun _=>rfl⟩,by simp,fun _=>⟨d,hd,?_,?_⟩⟩
    · intro j;simp [miss,pass]
    rw [←Eq (C∩_)]
    have m:=measureReal_mono (μ:=ν) (s₁:=B∩(C∩{x|miss (child x)=true})) (s₂:=C \ S d) (by
      intro x hx
      refine ⟨hx.2.1,fun hs=>?_⟩
      exact of_decide_eq_true hx.2.2 ⟨x,hx.1,hx.2.1,rfl,hs⟩)
    have hq:=mul_le_mul_of_nonneg_right hd.le (measureReal_nonneg (μ:=ν) (s:=C))
    have he:=measureReal_inter_add_diff (μ:=ν) (s:=C) (hm d)
    linarith
  · exact ⟨false,fun _=>false,by simp [h],fun _ _=>rfl,by simp⟩
#print axioms choose
end ConditionalPowers.ChosenDeficientWitness

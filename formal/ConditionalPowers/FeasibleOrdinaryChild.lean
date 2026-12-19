import ConditionalPowers.ActualPastLaw
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset
open scoped Classical ENNReal
namespace ConditionalPowers.FeasibleOrdinaryChild
variable {X U V D Y:Type*} [MeasurableSpace X] [Fintype V] [DecidableEq V]

/-- One relative-word deletion becomes a predictable test on the next
ordinary word on a positive parent. Feasibility is existential over
*all* actual continuations of an ordinary child, not merely its chosen
completion. All masses below are unnormalized in the original measure. -/
theorem lift (μ:Measure X) [IsFiniteMeasure μ] (C:Set X) (hC:MeasurableSet C)
    (W:X→U) (w:X→V) (f:U→V) (hf:∀ x∈C,f (W x)=w x)
    (bad:Finset V) (e:ℝ) (hbad:(ProbabilityTheory.cond μ C).real (w ⁻¹' (bad:Set V))≤e)
    (test:D→Y→X→Prop) (cap:D→Y→ℝ) (certificate:D→Y→V→Prop)
    (hcert:∀ d y x,x∈C → test d y x → certificate d y (w x))
    (hcap:∀ d y (H:Finset V),(∀ v∈H,v∉bad ∧ certificate d y v) →
      (ProbabilityTheory.cond μ C).real (w ⁻¹' (H:Set V))≤cap d y) :
    ∃ mark:U→Bool,
      μ.real (C∩{x|mark (W x)=true})≤e*μ.real C ∧
      ∀ d y,μ.real (C∩{x|mark (W x)=false ∧ ∃ z∈C,W z=W x ∧ test d y z})≤cap d y*μ.real C := by
  classical
  let ν:=ProbabilityTheory.cond μ C
  have bound (E:X→Prop) (S:Finset V) (r:ℝ) (hsub:∀ x∈C,E x → w x∈S)
      (hb:ν.real (w ⁻¹' (S:Set V))≤r) : μ.real (C∩{x|E x})≤r*μ.real C := by
    have hq:=congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter hC (w ⁻¹' (S:Set V)) μ)
    rw [ENNReal.toReal_mul] at hq
    change ν.real (w ⁻¹' (S:Set V))*μ.real C=μ.real (C∩w ⁻¹' (S:Set V)) at hq
    exact (measureReal_mono (μ:=μ) (s₂:=C∩w ⁻¹' (S:Set V)) (fun x hx=>⟨hx.1,hsub x hx.1 hx.2⟩)).trans
      (hq.symm.le.trans (mul_le_mul_of_nonneg_right hb measureReal_nonneg))
  let mark:=fun u=>decide (f u∈bad)
  refine ⟨mark, bound _ bad e ?_ hbad,?_⟩
  · intro x hx hm
    rw [←hf x hx];exact of_decide_eq_true hm
  intro d y
  let H:=univ.filter (fun v:V=>v∉bad ∧ certificate d y v)
  apply bound _ H _ _ (hcap d y H (fun v hv=>(mem_filter.mp hv).2))
  rintro x hx ⟨hm,z,hz,he,ht⟩
  apply mem_filter.mpr
  have hW:w z=w x:=by rw [←hf z hz,←hf x hx,he]
  refine ⟨mem_univ _,?_,hW ▸ hcert d y z hz ht⟩
  rw [←hf x hx]
  exact of_decide_eq_false hm
#print axioms lift
end ConditionalPowers.FeasibleOrdinaryChild

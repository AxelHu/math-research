import ConditionalPowers.StoppedHistoryTests
import ConditionalPowers.NormalizedCopies
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real
open scoped Classical
namespace ConditionalPowers.TerminalTupleFiber
variable {X U I J:Type*} [MeasurableSpace X] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
  [Fintype I] [Fintype J] [DecidableEq J]

omit [Fintype I] in
/-- Exact original mass of a terminal label fibre, including possible
dummy padded strings. Only the pointwise stop factorization is needed. -/
theorem single (μ:Measure X) [IsFiniteMeasure μ] (T:X→U) (hm:Measurable T)
    (w:X→I) (f:U→I) (hf:∀ x,f (T x)=w x) (i:I) :
    (∑ u with f u=i,μ.real (T ⁻¹' {u}))=μ.real (w ⁻¹' {i}) := by
  let S:=univ.filter (fun u=>f u=i)
  have he:T ⁻¹' (S:Set U)=w ⁻¹' {i}:=by ext x;simp [S,hf]
  exact (sum_measureReal_preimage_singleton (μ:=μ) S (fun u _=>hm (measurableSet_singleton _))).trans (congrArg μ.real he)

omit [Fintype I] in
theorem tuple (μ:Measure X) [IsFiniteMeasure μ] (T:X→U) (hm:Measurable T)
    (w:X→I) (f:U→I) (hf:∀ x,f (T x)=w x) (v:J→I) :
    (∑ z:J→U with (fun j=>f (z j))=v,∏ j,μ.real (T ⁻¹' {z j}))=∏ j,μ.real (w ⁻¹' {v j}) := by
  rw [sum_filter]
  have Eq (z:J→U):(if (fun j=>f (z j))=v then ∏ j,μ.real (T ⁻¹' {z j}) else 0)=
    ∏ j,if f (z j)=v j then μ.real (T ⁻¹' {z j}) else 0 := by
    by_cases he:(fun j=>f (z j))=v
    · have hs j:f (z j)=v j:=congrFun he j;simp [hs]
    · have hn:∃ j,f (z j)≠v j:=by by_contra! hh;exact he (funext hh)
      obtain ⟨j,hj⟩:=hn
      rw [if_neg he];symm;exact prod_eq_zero (mem_univ j) (if_neg hj)
  simp_rw [Eq];rw [←Fintype.prod_sum (fun j:J=>fun u:U=>if f u=v j then μ.real (T ⁻¹' {u}) else 0)]
  apply prod_congr rfl;intro j _;rw [←sum_filter];exact single μ T hm w f hf _

/-- After grouping by the last block history, an individual retained
terminal tuple is charged only to its own history (no multiplicity). -/
theorem group_bound (μ:Measure X) [IsFiniteMeasure μ] (T:X→U) (hm:Measurable T)
    (w:X→I) (f:U→I) (hf:∀ x,f (T x)=w x) (E:Finset (J→U)) (S:Finset (J→I)) (H:(J→I)→ℝ)
    (hH:∀ v,0≤H v) (hE:∀ z∈E,(∏ j,μ.real (T ⁻¹' {z j}))≠0 →
      let v:=fun j=>f (z j);v∈S ∧ 1≤H v) :
    (∑ z∈E,∏ j,μ.real (T ⁻¹' {z j}))≤∑ v∈S,(∏ j,μ.real (w ⁻¹' {v j}))*H v := by
  let par:=fun (z:J→U) j=>f (z j)
  let p:=fun z:J→U=>∏ j,μ.real (T ⁻¹' {z j})
  have hp z:0≤p z:=prod_nonneg (fun _ _=>measureReal_nonneg)

  have hrew:(∑ z∈E,p z)=∑ z,if z∈E then p z else 0:=by rw [←sum_filter,filter_univ_mem]
  change (∑ z∈E,p z)≤_
  rw [hrew]
  calc
    _ ≤ ∑ z,if par z∈S then p z*H (par z) else 0 := sum_le_sum (fun z _=>by
      by_cases he:z∈E
      · rw [if_pos he];by_cases hz:p z=0
        · simp [hz]
        have he':=hE z he hz
        rw [if_pos he'.1];exact le_mul_of_one_le_right (hp _) he'.2
      · rw [if_neg he];split
        · exact mul_nonneg (hp _) (hH _)
        · exact le_rfl)
    _ = ∑ v,∑ z with par z=v,if v∈S then p z*H v else 0 :=
      by simp only [sum_filter];rw [sum_comm];apply sum_congr rfl;intro z _;simp
    _ = _ := by

      rw [show (∑ v∈S,(∏ j,μ.real (w ⁻¹' {v j}))*H v)=∑ v,if v∈S then (∏ j,μ.real (w ⁻¹' {v j}))*H v else 0 by rw [←sum_filter,filter_univ_mem]]
      apply sum_congr rfl;intro v _;by_cases hv:v∈S
      · simp only [hv,if_true,←sum_mul];rw [show (∑ z with par z=v,p z)=_ from tuple μ T hm w f hf v]
      · simp [hv]
#print axioms tuple
#print axioms group_bound
end ConditionalPowers.TerminalTupleFiber

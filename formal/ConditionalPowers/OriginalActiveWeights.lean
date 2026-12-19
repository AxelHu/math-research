import ConditionalPowers.StoppedActiveCells
import ConditionalPowers.RetainedCopies
import ConditionalPowers.OriginalCellAverage
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Metric
open scoped Classical ENNReal
namespace ConditionalPowers.OriginalActiveWeights
open StoppedCellWeights StoppedActiveCells
variable {X U C:Type*} [MeasurableSpace X] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] [DecidableEq C]

/-- Exact real mass of the original cell, obtained by summing all
terminal labels in it before deletion. -/
theorem initial_eq (μ:Measure X) [IsFiniteMeasure μ] (T:X→U) (hT:Measurable T) (lab:U→C) (c:C) :
    initial lab (fun u=>μ.real (T ⁻¹' {u})) c=μ.real {x|lab (T x)=c}:=by
  classical
  let S:=univ.filter (fun u=>lab u=c)
  have e:T ⁻¹' (S:Set U)={x|lab (T x)=c}:=by ext x;simp [S]
  rw [←e,←sum_measureReal_preimage_singleton S (fun _ _=>hT (measurableSet_singleton _))]
  simp only [initial,Finset.sum_filter,S]

omit [DecidableEq C] in
theorem cell_meas (T:X→U) (hT:Measurable T) (lab:U→C) (c:C):MeasurableSet {x|lab (T x)=c}:=
  hT (MeasurableSet.of_discrete (s:={u|lab u=c}))

/-- Keep the original probability of a terminal word outside the deleted
set. The active weights are exactly those of the conditional law on the
*original* cell, not a renormalization on its survivors. Empty cells
are harmless as no active positive word belongs to them. -/
theorem conditional (μ:Measure X) [IsFiniteMeasure μ] (T:X→U) (hT:Measurable T)
    (lab:U→C) (c:C) (bad:Finset U):
    let p:=fun u=>μ.real (T ⁻¹' {u})
    let h:=fun u=>if u∈bad then 0 else p u
    let B:={x|lab (T x)=c}
    let ν:=ProbabilityTheory.cond μ B
    ∀ u:active lab h c,μ B≠0 ∧ u.val∉bad ∧ ν.real (T ⁻¹' {u.val})=kept lab p h c u.val := by
  classical
  intro p h B ν u
  obtain ⟨hc,hp⟩:=StoppedActiveCells.mem.mp u.property
  have hu:u.val∉bad:=by intro H;exact hp (if_pos H)
  have he:h u.val=p u.val:=if_neg hu
  have hs:T ⁻¹' {u.val}⊆B:=fun x hx=>show lab (T x)=c by rw [show T x=u.val from hx,hc]
  have hB:μ B≠0:=by intro H;apply hp;rw [he];change (μ (T ⁻¹' {u.val})).toReal=0;rw [measure_mono_null hs H,ENNReal.toReal_zero]
  have hr:μ.real B≠0:=ENNReal.toReal_ne_zero.mpr ⟨hB,measure_ne_top _ _⟩
  have eq:=congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter (cell_meas T hT lab c) (T ⁻¹' {u.val}) μ)
  rw [ENNReal.toReal_mul,inter_eq_right.mpr hs] at eq
  refine ⟨hB,hu,?_⟩;rw [kept,if_pos hc,he,initial_eq μ T hT lab c]
  exact (eq_div_iff hr).mpr eq

theorem deleted (μ:Measure X) [IsFiniteMeasure μ] (T:X→U) (hT:Measurable T) (bad:Finset U):
    (∑ u,(μ.real (T ⁻¹' {u})-(if u∈bad then 0 else μ.real (T ⁻¹' {u}))))=μ.real (T ⁻¹' (bad:Set U)) := by
  classical
  rw [←sum_measureReal_preimage_singleton bad (fun _ _=>hT (measurableSet_singleton _))]
  rw [←filter_univ_mem bad,sum_filter];apply sum_congr rfl;intro u _
  by_cases he:u∈bad <;> simp [he]
#print axioms conditional
#print axioms deleted
end ConditionalPowers.OriginalActiveWeights

import ChainOptima.Positive.FromSpan
import ChainOptima.Obstruction.Cubic
import ChainOptima.Obstruction.Hierarchy

/-! All three sharp examples use the same closed-cone family and
optimality predicates as the positive results. Faithfulness is tested
on singleton masses, hence implies independence even as measures. -/

noncomputable section
namespace ChainOptima.Positive

open SharpChain SharpChain.Sample MeasureTheory Module Obstruction
open scoped Classical

def faithful {n : ℕ} (C : Family (Fin n → ℝ) Node) : Prop :=
  Function.Injective (fun p : Fin n → ℝ => fun x : Node => C.mass {x} p)

theorem varying_gaps : spanGaps Obstruction.basis := by
  intro μ hμ hm
  letI := hμ
  exact span_gap μ hm

theorem section_gaps : spanGaps Four.slice := by
  intro μ hμ hm
  letI := hμ
  exact (Four.slice_optimum μ hm).1

theorem ties_gaps : spanGaps Four.full := by
  intro μ hμ hm
  letI := hμ
  exact (Four.full_optimum μ hm).1

def varying := ofSpan Obstruction.basis varying_gaps
def uniqueSection := ofSpan Four.slice section_gaps
def ties := ofSpan Four.full ties_gaps

theorem varying_failure :
    faithful varying ∧ IsClosed varying.cone ∧ ¬ varying.finiteValue := by
  have hc := span_closed Obstruction.basis varying_gaps
  refine ⟨basis_independent,hc,fun hf => ?_⟩
  have hd : finrank ℝ (Fin 3 → ℝ) ≤ 3 := by rw [finrank_pi,Fintype.card_fin]
  have hu := (varying.three_iff hd hc).mp hf
  obtain ⟨F,hF⟩ := span_core_bound _ varying_gaps hu
  obtain ⟨μ,hμ,hm,⟨_,hg⟩,he⟩ := unbounded F.card
  obtain ⟨T,ht⟩ := hg.attained
  exact (not_lt.mpr (Finset.card_le_card (hF μ hμ hm T ht))) (he T ht)

theorem same_core (p : Fin 3 → ℝ) (hp : p ∈ uniqueSection.cone) :
    BestChain (uniqueSection.law p) (branch 0) ∧
      ∀ T, BestChain (uniqueSection.law p) T →
        positiveCore (atom (uniqueSection.law p)) T =
          positiveCore (atom (uniqueSection.law p)) (branch 0) := by
  exact (Four.slice_optimum (uniqueSection.law p) (realization_span Four.slice hp)).2

theorem section_failure :
    faithful uniqueSection ∧ IsClosed uniqueSection.cone ∧
      uniqueSection.boundedCores uniqueSection.cone ∧ ¬ uniqueSection.uniformMargin := by
  refine ⟨Four.slice_independent,span_closed _ section_gaps,⟨branch 0,?_⟩,?_⟩
  · intro p hp T ht
    rw [(same_core p hp).2 T ht]
    exact Finset.filter_subset _ _
  rintro ⟨L,hL,F,hf⟩
  obtain ⟨μ,hμ,hm,hn⟩ := Four.slice_failure hL F
  letI := hμ
  obtain ⟨p,hp,rfl⟩ := (span_covers _ section_gaps μ).mpr hm
  exact hn (hf p hp)

theorem universal_winner (p : Fin 4 → ℝ) (hp : p ∈ ties.cone) :
    BestChain (ties.law p) (branch 0) :=
  (Four.full_optimum _ (realization_span Four.full hp)).2

theorem tied_cores (N : ℕ) :
    ∃ p ∈ ties.cone, ∃ T, BestChain (ties.law p) T ∧
      N < (positiveCore (atom (ties.law p)) T).card := by
  obtain ⟨μ,hμ,hm,he⟩ := Four.full_unbounded N
  letI := hμ
  obtain ⟨p,hp,rfl⟩ := (span_covers _ ties_gaps μ).mpr hm
  exact ⟨p,hp,he⟩

theorem ties_failure :
    faithful ties ∧ IsClosed ties.cone ∧ ties.finiteValue ∧ ¬ ties.boundedCores ties.cone := by
  refine ⟨Four.full_independent,span_closed _ ties_gaps,?_,?_⟩
  · exact ⟨1,(ties.formula_iff_list _).mpr ⟨fun _ => branch 0,fun _ => branch_linear 0,
      fun p hp => ⟨0,universal_winner p hp⟩⟩⟩
  rintro ⟨F,hF⟩
  obtain ⟨p,hp,T,ht,he⟩ := tied_cores F.card
  exact (not_lt.mpr (Finset.card_le_card (hF p hp T ht))) he

end ChainOptima.Positive

import ChainOptima.ParetoActive
import ChainOptima.FirstVariation

/-! A fixed finite set of points suffices for all optimal positive
cores in an entire finitely generated cone of finite measures. -/

noncomputable section
namespace ChainOptima

open SharpChain

open MeasureTheory SharpChain.Sample
open scoped Classical NNReal

variable {α ι : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] {n : ℕ}

theorem mixture_real (a : ι → ℝ≥0) (E : Set α) :
    (∑ i, a i • μ i).real E = ∑ i, (a i:ℝ) * (μ i).real E := by
  rw [measureReal_def,Measure.finset_sum_apply,ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact measureReal_nnreal_smul_apply (μ := μ i) (s := E) (a i)
  exact fun i _ => measure_ne_top _ _

theorem mixture_atom (a : ι → ℝ≥0) :
    atom (∑ i, a i • μ i) = combination (fun i => atom (μ i)) (fun i => a i) := by
  funext x
  exact mixture_real μ a {x}

variable [PartialOrder α] [MeasurableSingletonClass α]

theorem mixture_points (hn : ∀ T : Finset α, LinearSet T → T.card ≤ n) :
    ∃ F : Finset α, ∀ (a : ι → ℝ≥0) (U : Finset α), BestChain (∑ i, a i • μ i) U →
      positiveCore (atom (∑ i, a i • μ i)) U ⊆ F := by
  have hd (T : Finset α) (hT : LinearSet T) (U : Finset α) (hU : U ⊆ T) : LinearSet U :=
    fun _ _ hx hy => hT (hU hx) (hU hy)
  obtain ⟨F,hF⟩ := all_max_points (P := {T | LinearSet T}) (W := fun i => atom (μ i))
    (fun i => atom_finite_upper (μ i)) (fun i => atom_nonneg (μ i)) hn hd
  refine ⟨F,?_⟩
  intro a U hU
  rw [mixture_atom]
  refine hF (fun i => a i) (fun i => (a i).coe_nonneg) U hU.1 ?_
  intro T hT
  have hh := hU.compare T hT
  rw [outside_atoms,outside_atoms,mixture_atom] at hh
  linarith only [hh]

def coreCandidates (F : Finset α) := F.powerset.filter LinearSet

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem mem_coreCandidates {F U : Finset α} : U ∈ coreCandidates F ↔ LinearSet U ∧ U ⊆ F := by
  simp only [coreCandidates,Finset.mem_filter,Finset.mem_powerset,and_comm]

theorem mixture_candidate (hn : ∀ T : Finset α, LinearSet T → T.card ≤ n)
    (a : ι → ℝ≥0) {F : Finset α}
    (hF : ∀ U, BestChain (∑ i, a i • μ i) U → positiveCore (atom (∑ i, a i • μ i)) U ⊆ F) :
    ∃ T ∈ coreCandidates F, BestChain (∑ i, a i • μ i) T := by
  obtain ⟨T,hT,ht,_⟩ := measure_chain_gap (∑ i, a i • μ i) hn
  have hb : BestChain (∑ i, a i • μ i) T := ⟨hT.1,ht.symm⟩
  have he : positiveCore (atom (∑ i, a i • μ i)) T = T :=
    Finset.filter_true_of_mem hT.2
  refine ⟨T,mem_coreCandidates.mpr ⟨hT.1,?_⟩,hb⟩
  exact he ▸ hF T hb

end ChainOptima

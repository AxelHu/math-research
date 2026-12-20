import ChainOptima.IsolatedChain
import SharpChain.Law

/-! A closest finite chain always exists at bounded height. Moreover,
all near minimizers are minimizers, and their positive cores form a
finite family. No lattice structure or measurable rank is required. -/

noncomputable section
namespace ChainOptima

open SharpChain

open MeasureTheory SharpChain.Sample
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ]

theorem atom_finite_upper : FiniteUpper (atom μ) := by
  intro b hb
  by_contra hi
  obtain ⟨n,hn⟩ := exists_nat_gt (μ.real Set.univ / b)
  obtain ⟨T,hT,hc⟩ := Set.Infinite.exists_subset_card_eq hi n
  apply ((div_lt_iff₀ hb).mp hn).not_ge
  calc
    (n:ℝ)*b = ∑ _ ∈ T, b := by rw [Finset.sum_const,nsmul_eq_mul,hc]
    _ ≤ ∑ x ∈ T, μ.real {x} := Finset.sum_le_sum (fun _ hx => hT hx)
    _ = μ.real T := sum_measureReal_singleton _
    _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)

theorem outside_atoms (T : Finset α) :
    μ.real (T : Set α)ᶜ = μ.real Set.univ - ∑ x ∈ T, atom μ x := by
  rw [measureReal_compl T.measurableSet, ← sum_measureReal_singleton T]
  rfl

variable [PartialOrder α]

theorem measure_chain_gap {n : ℕ} (hn : ∀ T : Finset α, LinearSet T → T.card ≤ n) :
    ∃ T ∈ positiveChains (atom μ), chainDistance μ = μ.real (T : Set α)ᶜ ∧
      ∃ (F : Finset α) (ε : ℝ), 0 < ε ∧
      ∀ U : Finset α, LinearSet U →
        μ.real (U : Set α)ᶜ < chainDistance μ + ε →
        μ.real (U : Set α)ᶜ = chainDistance μ ∧ positiveCore (atom μ) U ⊆ F := by
  obtain ⟨T,hT,F,e,he,ht⟩ := chain_isolation hn (atom_nonneg μ) (atom_finite_upper μ)
  have hd : chainDistance μ = μ.real (T : Set α)ᶜ := by
    refine le_antisymm (distance_le μ T hT.1) (le_csInf (outside_nonempty μ) ?_)
    rintro _ ⟨U,hU,rfl⟩
    rw [outside_atoms, outside_atoms]
    exact sub_le_sub_left (ht U hU).1 _
  refine ⟨T,hT,hd,F,e,he,?_⟩
  intro U hU hb
  rw [hd, outside_atoms, outside_atoms] at hb
  obtain ⟨hh,hsub⟩ := (ht U hU).2 (by linarith only [hb])
  exact ⟨by rw [hd,outside_atoms,outside_atoms,hh],hsub⟩

theorem optimal_cores_finite {n : ℕ} (hn : ∀ T : Finset α, LinearSet T → T.card ≤ n) :
    {V | ∃ U : Finset α, LinearSet U ∧ μ.real (U : Set α)ᶜ = chainDistance μ ∧
      V = positiveCore (atom μ) U}.Finite := by
  obtain ⟨_,_,_,F,_,he,ht⟩ := measure_chain_gap μ hn
  refine F.powerset.finite_toSet.subset ?_
  rintro V ⟨U,hU,hb,rfl⟩
  exact Finset.mem_powerset.mpr (ht U hU (by rw [hb]; exact lt_add_of_pos_right _ he)).2

omit [MeasurableSingletonClass α] in
theorem rank_chain_gap [OrderTop α] {r : α → ℕ} (ho : MeasurableSet (orderedEvent α))
    (hr : StrictMono r) :
    ∃ T ∈ positiveChains (atom μ), chainDistance μ = μ.real (T : Set α)ᶜ ∧
      ∃ (F : Finset α) (ε : ℝ), 0 < ε ∧
      ∀ U : Finset α, LinearSet U →
        μ.real (U : Set α)ᶜ < chainDistance μ + ε →
        μ.real (U : Set α)ᶜ = chainDistance μ ∧ positiveCore (atom μ) U ⊆ F := by
  haveI := singletons ho
  exact measure_chain_gap μ (fun _ ht => card_chain hr ht)

end ChainOptima

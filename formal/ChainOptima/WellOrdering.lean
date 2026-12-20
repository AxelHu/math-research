import ChainOptima.JointLaw
import ChainOptima.Threshold

/-! A characterization on a single measure. The entire spectrum of
chain costs is well ordered, and each value has finitely many positive
cores. The smallest strictly positive defect is attained if it exists. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory SharpChain.Sample
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [PartialOrder α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def WellOrderedCosts (μ : Measure α) : Prop :=
  ∀ Q : Set (Finset α), (∀ T ∈ Q, LinearSet T) → Q.Nonempty →
    ∃ T ∈ Q, ∀ U ∈ Q, μ.real (T : Set α)ᶜ ≤ μ.real (U : Set α)ᶜ

theorem finite_atoms_iff_ordered (μ : Measure α) [IsFiniteMeasure μ] :
    ChainFiniteOn (atoms μ) ↔ WellOrderedCosts μ := by
  refine ⟨fun h _ => subclass_best μ h,?_⟩
  intro h C hs hc
  let Q := {T : Finset α | (T : Set α) ⊆ C}
  have hq (T) (ht : T ∈ Q) : LinearSet T :=
    fun _ _ hx hy => hc.total (ht hx) (ht hy)
  have he : (∅ : Finset α) ∈ Q := fun _ hx => (Finset.notMem_empty _ hx).elim
  obtain ⟨T,ht,hm⟩ := h Q hq ⟨∅,he⟩
  refine T.finite_toSet.subset ?_
  intro x hx
  by_contra hn
  have hi : insert x T ∈ Q := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx
    exact ht hy
  have hh := hm _ hi
  rw [outside_atoms,outside_atoms,Finset.sum_insert hn] at hh
  have hp : 0 < atom μ x := hs hx
  linarith only [hh,hp]

theorem finite_cores_at (h : ChainFiniteOn (atoms μ)) (b : ℝ) :
    {V | ∃ T : Finset α, LinearSet T ∧ μ.real (T : Set α)ᶜ = b ∧
      V = positiveCore (atom μ) T}.Finite := by
  let Q := {T : Finset α | LinearSet T ∧ μ.real (T : Set α)ᶜ = b}
  obtain ⟨F,hF⟩ := simultaneous_chains (fun _ : Unit => μ) (fun _ => h)
    (Q := Q) (fun _ ht => ht.1) one_le_two
  refine F.powerset.finite_toSet.subset ?_
  rintro _ ⟨T,ht,hb,rfl⟩
  obtain ⟨U,hu,_,he⟩ := hF T ⟨ht,hb⟩
  refine Finset.mem_powerset.mpr ?_
  intro x hx
  by_contra hn
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
  have hh : 0 < μ.real ((T \ F : Finset α) : Set α) := hp.trans_le
    (measureReal_mono (Set.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hx,hn⟩)))
  have hx := he ()
  rw [hu.2,hb] at hx
  linarith only [hx,hh]

theorem sharp_gap (h : ChainFiniteOn (atoms μ))
    (hne : ∃ T : Finset α, LinearSet T ∧ chainDistance μ < μ.real (T : Set α)ᶜ) :
    ∃ e, DistanceGap μ e ∧
      ∃ T : Finset α, LinearSet T ∧ μ.real (T : Set α)ᶜ = chainDistance μ + e := by
  let Q := {T : Finset α | LinearSet T ∧ chainDistance μ < μ.real (T : Set α)ᶜ}
  obtain ⟨T,ht,hm⟩ := subclass_best μ h (Q := Q) (fun _ hu => hu.1) hne
  obtain ⟨_,he⟩ := chain_finite_distance_gap μ h
  refine ⟨_,⟨sub_pos.mpr ht.2,he.attained,?_⟩,T,ht.1,?_⟩
  · intro U hu hx
    refine ⟨hu,le_antisymm ?_ (distance_le μ U hu)⟩
    by_contra! hl
    linarith only [hm U ⟨hu,hl⟩,hx]
  ring

omit [IsFiniteMeasure μ] in
theorem lex_exists_of_secondary (h : ChainFiniteOn (atoms ν)) (hm : ∃ T, BestChain μ T) :
    ∃ T, LexChain μ ν T := by
  exact subclass_best ν h (Q := {T | BestChain μ T}) (fun _ ht => ht.1) hm

end ChainOptima

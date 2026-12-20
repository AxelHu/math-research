import ChainOptima.Projected
import ChainOptima.Truncation

/-! A finite list of laws admits a single simultaneous improvement map
on any prescribed family of finite chains. This includes constraints
which are not preserved by deleting null points. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory SharpChain.Sample
open scoped Classical

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [PartialOrder α]
    {Q : Set (Finset α)} {L : ℝ}

theorem simultaneous_chains [Finite ι] (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)]
    (h : ∀ i, ChainFiniteOn (atoms (μ i))) (hQ : ∀ T ∈ Q, LinearSet T) (hL : 1 ≤ L) :
    ∃ F : Finset α, ∀ T ∈ Q, ∃ U ∈ Q, U ⊆ F ∧ ∀ i,
      (μ i).real (U : Set α)ᶜ + (L-1) * (μ i).real ((T \ F : Finset α) : Set α) ≤
        (μ i).real (T : Set α)ᶜ := by
  let W := fun i => atom (μ i)
  let A := ⋃ i, atoms (μ i)
  have hp : ChainFiniteOn A := ChainFiniteOn.iUnion h
  have hs : trim W '' Q ⊆ chainsIn A := by
    rintro _ ⟨T,ht,rfl⟩
    have hh : trim W T ⊆ T := Finset.filter_subset _ _
    refine ⟨fun _ _ hx hy => hQ T ht (hh hx) (hh hy),?_⟩
    intro x hx
    exact Set.mem_iUnion.mpr (Finset.mem_filter.mp hx).2
  obtain ⟨F,hF⟩ := joint_projected hp.system hs
    (fun i => controlled_measure _ (μ i)) (fun i => atom_nonneg _) hL
  refine ⟨F,?_⟩
  intro T hT
  obtain ⟨U,hu,hU,he⟩ := hF T hT
  refine ⟨U,hu,hU,?_⟩
  intro i
  have hh := he i
  rw [boost_sum] at hh
  rw [outside_atoms,outside_atoms,← sum_measureReal_singleton (T \ F)]
  unfold W atom at hh
  unfold atom
  linarith only [hh]

theorem subclass_best (μ : Measure α) [IsFiniteMeasure μ] (h : ChainFiniteOn (atoms μ))
    (hQ : ∀ T ∈ Q, LinearSet T) (hne : Q.Nonempty) :
    ∃ T ∈ Q, ∀ U ∈ Q, μ.real (T : Set α)ᶜ ≤ μ.real (U : Set α)ᶜ := by
  obtain ⟨F,hF⟩ := simultaneous_chains (fun _ : Unit => μ) (fun _ => h) hQ (L := 1) le_rfl
  let A := F.powerset.filter (· ∈ Q)
  have aux (U) (hU : U ∈ Q) : ∃ T ∈ A, μ.real (T : Set α)ᶜ ≤ μ.real (U : Set α)ᶜ := by
    obtain ⟨T,ht,hT,he⟩ := hF U hU
    refine ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,ht⟩,?_⟩
    simpa only [sub_self,zero_mul,add_zero] using he ()
  obtain ⟨U,hU⟩ := hne
  obtain ⟨T,ht,_⟩ := aux U hU
  obtain ⟨V,hV,hv⟩ := A.exists_min_image (fun S => μ.real (S : Set α)ᶜ) ⟨T,ht⟩
  refine ⟨V,(Finset.mem_filter.mp hV).2,?_⟩
  intro S hS
  obtain ⟨R,hR,he⟩ := aux S hS
  exact (hv R hR).trans he

end ChainOptima

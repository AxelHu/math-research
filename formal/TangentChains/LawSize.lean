import TangentChains.CoreSize
import ChainOptima.Positive.Model

/-! The cardinality criterion for the finite-measure model of #197.
The ambient poset is arbitrary. Only the point masses enter the proof. -/

noncomputable section
namespace TangentChains

open ChainOptima ChainOptima.Positive MeasureTheory SharpChain SharpChain.Sample
open scoped Classical

variable {α E : Type*} [AddCommGroup E] [Module ℝ E]

theorem parametrized_representation (K : Set E)
    [Module.Finite ℝ (Submodule.span ℝ K)] (W : E → α → ℝ)
    (hw : ∀ x, ∃ f : E →ₗ[ℝ] ℝ, ∀ p ∈ K, f p = W p x) :
    ∃ S : Finset E, Represented (W '' K) S W := by
  obtain ⟨S,hs,_,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ K
  refine ⟨S,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have hm : p ∈ Submodule.span ℝ (S : Set E) := by
    rw [he]
    exact Submodule.subset_span hp
  obtain ⟨a,_,ha⟩ := Submodule.mem_span_finset.mp hm
  refine ⟨a,?_⟩
  funext x
  obtain ⟨f,hf⟩ := hw x
  have h := congrArg f ha
  rw [map_sum,hf p hp] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun i hi => by rw [map_smul,smul_eq_mul,hf i (hs hi)]

variable [MeasurableSpace α] [PartialOrder α] [MeasurableSingletonClass α]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem chains_hereditary : Hereditary {T : Finset α | LinearSet T} :=
  fun _ _ hT hs _ _ hx hy => hT (hs hx) (hs hy)

theorem optimal_iff_best (μ : Measure α) [IsFiniteMeasure μ] (T : Finset α) :
    Optimal {U | LinearSet U} (atom μ) T ↔ BestChain μ T := by
  constructor
  · rintro ⟨ht,ho⟩
    refine ⟨ht,le_antisymm (le_csInf (outside_nonempty μ) ?_) (distance_le μ T ht)⟩
    rintro _ ⟨U,hu,rfl⟩
    rw [outside_atoms,outside_atoms]
    exact sub_le_sub_left (ho U hu) _
  intro ht
  refine ⟨ht.1,?_⟩
  intro U hu
  have h := ht.compare U hu
  rw [outside_atoms,outside_atoms] at h
  linarith only [h]

theorem law_coverage (K : Set E) [Module.Finite ℝ (Submodule.span ℝ K)]
    (μ : E → Measure α) [∀ p, IsFiniteMeasure (μ p)]
    (hw : ∀ x, ∃ f : E →ₗ[ℝ] ℝ, ∀ p ∈ K, f p = atom (μ p) x) :
    (∃ F : Finset α, ∀ p ∈ K, ∀ T, BestChain (μ p) T → positiveCore (atom (μ p)) T ⊆ F) ↔
      ∃ n : ℕ, ∀ p ∈ K, ∀ T, BestChain (μ p) T → (positiveCore (atom (μ p)) T).card ≤ n := by
  obtain ⟨_,hr⟩ := parametrized_representation K (fun p => atom (μ p)) hw
  have hh := cover_iff_size_of_representation chains_hereditary hr
    (fun i => (controlled_measure Set.univ (μ i)).small)
    (by rintro _ ⟨p,_,rfl⟩; exact atom_nonneg (μ p))
  simpa only [Covers,SizeBound,Set.forall_mem_image,optimal_iff_best] using hh

theorem family_coverage [FiniteDimensional ℝ E] (C : Family E α) {K : Set E} (hk : K ⊆ C.cone) :
    C.boundedCores K ↔ ∃ n : ℕ, ∀ p ∈ K, ∀ T, BestChain (C.law p) T →
        (positiveCore (atom (C.law p)) T).card ≤ n :=
  law_coverage K C.law (fun x => ⟨C.mass {x},fun _ hp => C.eval (hk hp) _⟩)

end TangentChains

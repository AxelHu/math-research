import SharpChain.Law
import SharpChain.WholeWidth

/-! Reduction to singleton masses on a finite set of full measure.
The ambient space need not be finite, and points of zero mass in the
chosen set are allowed. -/

noncomputable section
namespace SharpChain.Profile

open MeasureTheory Sample
open scoped Classical

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Finset α}

def Carried (μ : Measure α) (S : Finset α) : Prop :=
  ∀ᵐ x ∂μ, x ∈ S

namespace Carried

variable [MeasurableSingletonClass α] [IsFiniteMeasure μ]

theorem mass (h : Carried μ S) (E : Set α) :
    μ.real E = ∑ x ∈ S with x ∈ E, atom μ x := by
  simp only [atom, sum_measureReal_singleton]
  apply measureReal_congr
  exact Filter.Eventually.mono h (fun x hx =>
    propext ⟨fun hE => Finset.mem_filter.mpr ⟨hx,hE⟩,fun hE => (Finset.mem_filter.mp hE).2⟩)

theorem outside (h : Carried μ S) (K : Finset α) :
    μ.real (K : Set α)ᶜ = ∑ x ∈ S \ K, atom μ x := by
  rw [h.mass]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp

theorem prod (h : Carried μ S) : Carried (μ.prod μ) (S ×ˢ S) := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (S ×ˢ S).measurableSet).mpr
  exact Filter.Eventually.mono h fun _ hx =>
    Filter.Eventually.mono h fun _ hy => Finset.mem_product.mpr ⟨hx,hy⟩

omit [MeasurableSingletonClass α] in
theorem pair_mass (μ : Measure α) [IsFiniteMeasure μ] (x y : α) :
    atom (μ.prod μ) (x,y) = atom μ x * atom μ y := by
  unfold atom
  rw [← Set.singleton_prod_singleton,measureReal_prod_prod]

variable [PartialOrder α]

theorem pairs (h : Carried μ S) :
    (μ.prod μ).real (crossings α) = crossMass S S (atom μ) := by
  rw [h.prod.mass, Finset.sum_filter, Finset.sum_product]
  unfold crossMass
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ => by
    simp only [crossings,Set.mem_setOf_eq,pair_mass]

theorem closest (h : Carried μ S) :
    ∃ T ⊆ S, LinearSet T ∧ chainDistance μ = μ.real (T : Set α)ᶜ := by
  obtain ⟨T,ht,hc,hm⟩ := best_on S (atom μ)
  refine ⟨T,ht,hc,le_antisymm (distance_le μ T hc) ?_⟩
  apply le_csInf (outside_nonempty μ)
  rintro _ ⟨K,hK,rfl⟩
  rw [h.outside, h.outside]
  have hlin : LinearSet (S ∩ K) :=
    fun _ _ hx hy => hK (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
  have he : S \ (S ∩ K) = S \ K := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hh := hm _ Finset.inter_subset_left hlin
  rwa [he] at hh

theorem bound (h : Carried μ S) {D : ℝ} {K : Finset α} (hc : LinearSet K)
    (he : (∑ x ∈ S \ K, atom μ x)^2 ≤ D * crossMass S S (atom μ)) :
    chainDistance μ ^ 2 ≤ D * (μ.prod μ).real (crossings α) := by
  rw [h.pairs]
  rw [← h.outside] at he
  exact (pow_le_pow_left₀ (distance_nonneg μ) (distance_le μ K hc) 2).trans he

end Carried
end SharpChain.Profile

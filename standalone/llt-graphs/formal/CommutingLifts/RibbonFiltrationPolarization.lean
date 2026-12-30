module

public import CommutingLifts.RibbonFiltrationSpan

/-!
# Polarization along the rows

For a set s of slots, substitute into every row the sum of its vectors
indexed by s. The expansion is indexed by row-preserving maps with image
contained in s. Subtracting smaller images isolates those with image
exactly s. In particular, the full image gives the unnormalized sum over
row-preserving permutations, with no division in this step.
-/

@[expose] public section

namespace CommutingLifts.RibbonFiltration
noncomputable section

open Polynomial Finset
open scoped Classical



open TensorProduct
open scoped TensorProduct

variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V]


variable {I A : Type*} [Fintype I] (row : I → A)

/-- Permutations of the slots preserving each row. -/
def rowPerms : Finset (Equiv.Perm I) :=
  univ.filter fun σ => ∀ i, row (σ i) = row i

theorem mem_rowPerms {σ : Equiv.Perm I} :
    σ ∈ rowPerms row ↔ ∀ i, row (σ i) = row i := by
  simp only [rowPerms,mem_filter,mem_univ,true_and]

private def choices (s : Finset I) : Finset (I → I) :=
  Fintype.piFinset (fun i => s.filter fun j => row j = row i)

private theorem mem_choices {s : Finset I} {f : I → I} :
    f ∈ choices row s ↔ univ.image f ⊆ s ∧ ∀ i, row (f i) = row i := by
  simp only [choices,Fintype.mem_piFinset,mem_filter,image_subset_iff,
    mem_univ,forall_const,forall_and]

private def onto (s : Finset I) : Finset (I → I) :=
  (choices row s).filter fun f => univ.image f = s

private theorem split_image (s : Finset I) (F : (I → I) → V) :
    ∑ t ∈ s.powerset, ∑ f ∈ onto row t, F f = ∑ f ∈ choices row s, F f := by
  have he : ∀ f ∈ choices row s, univ.image f ∈ s.powerset :=
    fun _ hf => mem_powerset.mpr ((mem_choices row).mp hf).1
  rw [← sum_fiberwise_of_maps_to (g := fun f => univ.image f) he]
  refine sum_congr rfl fun t ht => ?_
  suffices onto row t = (choices row s).filter (fun f => univ.image f = t) by rw [this]
  ext f
  simp only [onto,mem_filter,mem_choices]
  constructor
  · rintro ⟨⟨h,hf⟩,e⟩
    exact ⟨⟨h.trans (mem_powerset.mp ht),hf⟩,e⟩
  · rintro ⟨⟨_,hf⟩,e⟩
    exact ⟨⟨e.subset,hf⟩,e⟩

variable (P : MultilinearMap (RingHom.id K) (fun _ : I => W) V)

private theorem choices_mem (m : I → W) (s : Finset I) :
    ∑ f ∈ choices row s, P (m ∘ f) ∈ generated K (repeated row P) := by
  let x := fun a : A => ∑ j ∈ s with row j = a, m j
  have he : repeated row P x ∈ generated K (repeated row P) :=
    Submodule.subset_span ⟨x,rfl⟩
  change P (fun i => ∑ j ∈ s with row j = row i, m j) ∈ _ at he
  rw [P.map_sum_finset (α := fun _ => I) (fun _ => m) (fun i =>
    s.filter fun j => row j = row i)] at he
  exact he

private theorem onto_mem (m : I → W) (s : Finset I) :
    ∑ f ∈ onto row s, P (m ∘ f) ∈ generated K (repeated row P) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hall := choices_mem row P m s
    rw [← split_image, ← add_sum_erase _ _ (mem_powerset_self s)] at hall
    have hrest : ∑ t ∈ s.powerset.erase s, ∑ f ∈ onto row t, P (m ∘ f) ∈
        generated K (repeated row P) := by
      refine Submodule.sum_mem _ fun t ht => ih t (Finset.ssubset_iff_subset_ne.mpr ?_)
      exact ⟨mem_powerset.mp (mem_erase.mp ht).2, (mem_erase.mp ht).1⟩
    simpa only [add_sub_cancel_right] using (generated K (repeated row P)).sub_mem hall hrest

/-- The sum over the row group lies in the span of repeated values. -/
theorem row_sum_mem (m : I → W) :
    ∑ σ ∈ rowPerms row, P (m ∘ σ) ∈ generated K (repeated row P) := by
  suffices ∑ σ ∈ rowPerms row, P (m ∘ σ) = ∑ f ∈ onto row univ, P (m ∘ f) by
    rw [this]
    exact onto_mem row P m univ
  refine sum_bij (fun σ _ => (σ : I → I)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ hσ
    exact mem_filter.mpr ⟨(mem_choices row).mpr ⟨subset_univ _,(mem_rowPerms row).mp hσ⟩,
      image_univ_of_surjective σ.surjective⟩
  · intro σ _ τ _ e
    exact Equiv.ext (congrFun e)
  · intro f hf
    obtain ⟨h,e⟩ := mem_filter.mp hf
    have hs : Function.Surjective f := by
      intro i
      have hi : i ∈ univ.image f := e.symm ▸ mem_univ i
      obtain ⟨j,_,hj⟩ := mem_image.mp hi
      exact ⟨j,hj⟩
    refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,?_,rfl⟩
    exact (mem_rowPerms row).mpr ((mem_choices row).mp h).2

end
end CommutingLifts.RibbonFiltration

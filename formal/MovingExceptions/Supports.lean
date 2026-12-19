import MovingExceptions.CoordinateSections

/-! Exact evaluation of the dimension profile from an anchored basis.
The basis terms need not be monomials or pure tensors. -/
namespace MovingExceptions
open Module Submodule

variable {σ ι : Type*}

noncomputable def anchored (I : Set σ) :
    ((σ → ℝ) → ℝ) →ₗ[ℝ] ((σ → ℝ) → ℝ) where
  toFun f := f ∘ freeze I 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smaller_support {J I : Set σ} (h : J ⊆ I) :
    supportedOn J ≤ supportedOn I :=
  fun _ hf _ _ he => hf _ _ (he.mono h)

theorem support_span (f : ι → (σ → ℝ) → ℝ) (s : ι → Set σ)
    (hs : ∀ i, f i ∈ supportedOn (s i))
    (hz : ∀ i x, (∃ j ∈ s i, x j = 0) → f i x = 0) (I : Set σ) :
    part (span ℝ (Set.range f)) I =
      span ℝ (Set.range fun i : {i // s i ⊆ I} => f i.val) := by
  let V := span ℝ (Set.range fun i : {i // s i ⊆ I} => f i.val)
  have hle : span ℝ (Set.range f) ≤ V.comap (anchored I) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change anchored I (f i) ∈ V
    by_cases h : s i ⊆ I
    · have he : anchored I (f i) = f i := by
        funext x
        apply hs i
        intro j hj
        simp [freeze,h hj]
      rw [he]
      exact subset_span ⟨⟨i,h⟩,rfl⟩
    obtain ⟨j,hj,hn⟩ := Set.not_subset.mp h
    have he : anchored I (f i) = 0 := by
      funext x
      exact hz i (freeze I 0 x) ⟨j,hj,by simp [freeze,hn]⟩
    rw [he]
    exact V.zero_mem
  apply le_antisymm
  · intro g hg
    have he : anchored I g = g := by
      funext x
      apply hg.2
      intro j hj
      simp [freeze,hj]
    exact he ▸ (show anchored I g ∈ V from hle hg.1)
  · apply span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    exact ⟨subset_span (Set.mem_range_self i),smaller_support hi (hs i)⟩

theorem support_count [Fintype ι] (f : ι → (σ → ℝ) → ℝ) (s : ι → Set σ)
    (hi : LinearIndependent ℝ f)
    (hs : ∀ i, f i ∈ supportedOn (s i))
    (hz : ∀ i x, (∃ j ∈ s i, x j = 0) → f i x = 0) (I : Set σ)
    [DecidablePred fun i => s i ⊆ I] :
    finrank ℝ (part (span ℝ (Set.range f)) I) = Fintype.card {i // s i ⊆ I} := by
  rw [support_span f s hs hz I]
  exact (linearIndependent_iff_card_eq_finrank_span.mp
    (hi.comp (fun i : {i // s i ⊆ I} => i.val) Subtype.val_injective)).symm

end MovingExceptions

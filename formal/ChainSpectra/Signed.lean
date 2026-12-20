import ChainSpectra.Weights

/-! The only exceptions for vector sums are invisible singletons. -/

open Set
namespace ChainSpectra

variable {I E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {K : Set (Set I)} {w : I → E}

theorem mass_local_iff (hk : Hereditary K) (hw : Summable w) :
    LocalCondition K (mass w) ↔ {i | {i} ∈ K ∧ w i = 0}.Finite := by
  constructor
  · intro h
    by_cases he : ∅ ∈ K
    · have hh := h _ he finite_empty
      rw [invisible_mass hw] at hh
      refine hh.subset ?_
      rintro i ⟨hi,hz⟩
      exact ⟨⟨notMem_empty _,by simpa using hi⟩,hz⟩
    · refine finite_empty.subset ?_
      rintro i ⟨hi,_⟩
      exact (he (hk hi (empty_subset _))).elim
  · intro h s _ _
    rw [invisible_mass hw]
    refine h.subset ?_
    rintro i ⟨hi,hz⟩
    exact ⟨hk hi.2 (singleton_subset_iff.mpr (mem_insert _ _)),hz⟩

theorem mass_criterion (hk : Hereditary K) (hw : Summable (fun i => ‖w i‖)) :
    {i | {i} ∈ K ∧ w i = 0}.Finite ↔
      ∀ H ⊆ K, IsClosed H → Hereditary H → ∀ a : Ordinal,
        tower (mass w '' H) a = mass w '' tower H a :=
  (mass_local_iff hk hw.of_norm).symm.trans (criterion hk (mass_continuous hw).continuousOn)

end ChainSpectra

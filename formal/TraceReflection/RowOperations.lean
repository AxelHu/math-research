import TraceReflection.Minor
import TraceReflection.Count

/-! Clearing square terms before reduction and assembling the bound. -/
namespace TraceReflection

open Module

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Replace a family of rows by nonzero scalar multiples, allowing any
correction in the span of the rows that are kept. In the binary check,
the kept rows include all pivot multiples and the appended pairs. -/
theorem adjusted_span (P : Submodule K V) (A B : I → V)
    (c : I → K) (hc : ∀ i, c i ≠ 0) (h : ∀ i, A i - c i • B i ∈ P) :
    P ⊔ Submodule.span K (Set.range A) = P ⊔ Submodule.span K (Set.range B) := by
  apply le_antisymm
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨_, h i, _, Submodule.smul_mem _ (c i) (Submodule.subset_span
        (Set.mem_range_self i)), sub_add_cancel _ _⟩
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have hmul : c i • B i ∈ P ⊔ Submodule.span K (Set.range A) := by
      rw [Submodule.mem_sup]
      exact ⟨_, P.neg_mem (h i), _, Submodule.subset_span (Set.mem_range_self i),
        by rw [neg_sub, sub_add_cancel]⟩
    simpa only [inv_smul_smul₀ (hc i)] using
      (P ⊔ Submodule.span K (Set.range A)).smul_mem (c i)⁻¹ hmul

/-- The bound on one special fiber suffices. Here H denotes the general
Hilbert function, and `upper` is the specialization inequality. -/
theorem nonic_length [FiniteDimensional K V] (R L : Submodule K V)
    (H : ℕ → ℕ) (base : finrank K R = 2 * (658008 - 98280))
    (pivots : 562032 + 577898 ≤ finrank K (R ⊔ L : Submodule K V))
    (upper : H 24 + finrank K (L.map R.mkQ) ≤ 20475) (survives : 0 < H 24)
    (early : ∀ q < 24, H q = coefficient 28 45 q) :
    H 24 = 1 ∧ (∑ q ∈ Finset.range 25, H q) = 15771484507251 := by
  have h := (nonic_corank R L (H 24) base pivots upper survives).1
  exact ⟨h, from_layers H early h⟩

end TraceReflection

import DependentRotations.Variation

/-!
The only Hilbert-space input needed by dyadic pairing is that
the squared size of a projection difference adds over adjacent cuts.
The orientation of the flag may be either increasing or decreasing.
-/

noncomputable section
namespace DependentRotations

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

structure Chain (N : ℕ) (P : ℕ → E →L[𝕜] E) : Prop where
  contract : ∀ i ≤ N, ∀ x, ‖P i x‖ ^ 2 ≤ ‖x‖ ^ 2
  gap : ∀ i j, i ≤ j → j ≤ N → ∀ x, ‖P j x - P i x‖ ^ 2 ≤ ‖x‖ ^ 2
  split : ∀ i j k, i ≤ j → j ≤ k → k ≤ N → ∀ x,
    ‖P j x - P i x‖ ^ 2 + ‖P k x - P j x‖ ^ 2 = ‖P k x - P i x‖ ^ 2

theorem projection_sq {U V : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U ≤ V) (x : E) :
    ‖V.starProjection x - U.starProjection x‖ ^ 2 =
      ‖V.starProjection x‖ ^ 2 - ‖U.starProjection x‖ ^ 2 := by
  have hu := U.starProjection_apply_mem x
  have hp : inner 𝕜 (V.starProjection x - U.starProjection x) (U.starProjection x) = 0 := by
    have hU := (U.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      (U.starProjection x) hu
    have hV := (V.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      (U.starProjection x) (h hu)
    rw [inner_sub_left] at hU hV ⊢
    rw [← sub_eq_zero.mp hU, ← sub_eq_zero.mp hV, sub_self]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hp
  rw [sub_add_cancel] at he
  simp only [sq]
  linarith

theorem chain_of_nested {N : ℕ} (U : ℕ → Submodule 𝕜 E)
    [∀ i, (U i).HasOrthogonalProjection]
    (h : (∀ i j, i ≤ j → j ≤ N → U i ≤ U j) ∨
         (∀ i j, i ≤ j → j ≤ N → U j ≤ U i)) :
    Chain N (fun i => (U i).starProjection) := by
  have hc : ∀ i, ∀ x : E, ‖(U i).starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    fun i x => pow_le_pow_left₀ (norm_nonneg _) ((U i).norm_starProjection_apply_le x) _
  refine ⟨fun i _ => hc i, ?_, ?_⟩
  · intro i j hij hj x
    rcases h with h|h
    · rw [projection_sq (h i j hij hj)]
      exact (sub_le_self _ (sq_nonneg _)).trans (hc j x)
    · rw [norm_sub_rev, projection_sq (h i j hij hj)]
      exact (sub_le_self _ (sq_nonneg _)).trans (hc i x)
  · intro i j k hij hjk hk x
    rcases h with h|h
    · rw [projection_sq (h i j hij (hjk.trans hk)), projection_sq (h j k hjk hk),
        projection_sq (h i k (hij.trans hjk) hk)]
      ring
    · rw [norm_sub_rev, projection_sq (h i j hij (hjk.trans hk)),
        norm_sub_rev ((U k).starProjection x), projection_sq (h j k hjk hk),
        norm_sub_rev ((U k).starProjection x), projection_sq (h i k (hij.trans hjk) hk)]
      ring

end DependentRotations

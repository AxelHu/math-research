import OrbitImages.Focus

/-!
The observer is chosen on one common focus event. For every finite
alphabet the mass of failures in decoding a pair of natural labels
from a fine label can be estimated on that same event. Only the
vectors have to be bounded; their labels need not be distinct.
-/

open MeasureTheory Module OrbitImages
open scoped Classical
namespace MultiplicativeConvolutions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [MeasurableSpace ι]

theorem decoding_bound (μ : Measure ι) [IsProbabilityMeasure μ]
    (P : ι → E →ₗ[ℝ] F) (δ : ℕ → ℝ) (p R : ℝ)
    (hδ : 0 ≤ δ 0) (hm : Monotone δ)
    (hstep : ∀ n, (R+2) * δ n ≤ δ (n+1))
    (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ U : Submodule ℝ E,
      let A := {i | Quiet U (δ (finrank ℝ U)) (P i)}
      p^(finrank ℝ E) ≤ μ.real A ∧
      ∀ (J : Type) [Fintype J] (z : J → E) (B : Type) (label : ι → J → B),
      (∀ j l, ‖z j - z l‖ ≤ R) →
      (∀ i j l, label i j = label i l → ‖P i (z j) - P i (z l)‖ ≤ δ 0) →
      μ.real {i | i ∈ A ∧ ∃ j l, label i j = label i l ∧ Far U (z j - z l)}
         ≤ (Fintype.card J : ℝ)^2 * p * μ.real A := by
  obtain ⟨U,hA,hgood⟩ := common_focus μ P δ p R hδ hm hstep hp hp'
  let A : Set ι := {i | Quiet U (δ (finrank ℝ U)) (P i)}
  have hmA : 0 < μ.real A := (pow_pos hp _).trans_le hA
  refine ⟨U,hA,?_⟩
  intro J _ z B label hz hl
  let bad (x : J × J) :=
    {i | i ∈ A ∧ label i x.1 = label i x.2 ∧ Far U (z x.1 - z x.2)}
  have hb (x : J × J) : μ.real (bad x) ≤ p * μ.real A := by
    by_cases hf : Far U (z x.1 - z x.2)
    · apply le_trans _ (hgood _ (hz _ _) hf)
      refine measureReal_mono ?_
      intro i hi
      exact ⟨hi.1, by rw [map_sub]; exact hl _ _ _ hi.2.1⟩
    · simpa [bad,hf] using (mul_nonneg hp.le hmA.le)
  apply le_trans _ ((measureReal_iUnion_fintype_le bad).trans
    ((Finset.sum_le_sum fun j _ => hb j).trans ?_))
  · refine measureReal_mono ?_
    rintro i ⟨hi,j,l,hj,hd⟩
    exact Set.mem_iUnion.mpr ⟨(j,l),hi,hj,hd⟩
  · simp [A, Fintype.card_prod, sq, mul_assoc]

end MultiplicativeConvolutions

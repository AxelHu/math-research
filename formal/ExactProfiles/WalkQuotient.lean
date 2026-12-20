import ExactProfiles.Walk
import ExactProfiles.Vectors

/-! Free coordinates of a quotient remain legible when the low letters
are inserted at any positions allowed by the nonnegative walk. -/

noncomputable section
namespace ExactProfiles.Walk

variable {d A B n e : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A grid observation with independent offsets in each coordinate. -/
theorem vector_grid (hc : A.Coprime B) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (p : Fin d → Walk A n e) (y t : Fin d → ℝ) :
    Function.Injective (fun w : Fin d → Fin n → Fin B => fun i =>
      ⌊(B : ℝ) ^ n * (applyWord (p i) (w i) (y i) + t i)⌋) := by
  intro w v h
  funext i
  exact grid_injective hc hA hB (p i) (y i) (t i) (congrFun h i)

/-- Select coordinates once, before fixing the lengths, walks, tails or
the remaining coordinates. Only a linear quotient map is required. -/
theorem quotient_words (F : (Fin d → ℝ) →ₗ[ℝ] E) (hF : Function.Surjective F) :
    ∃ I : Finset (Fin d), I.card = Module.finrank ℝ E ∧
      ∀ (A B n e : ℕ), A.Coprime B → 2 ≤ A → 2 ≤ B →
        ∀ (p : Fin d → Walk A n e) (y fixed : Fin d → ℝ),
          Function.Injective (fun w : I → Fin n → Fin B =>
          F (Vectors.place I (fun i c => applyWord (p i) c (y i)) fixed w)) := by
  obtain ⟨I,hc,hi⟩ := Vectors.exists_alphabet_slice.{0, _} F hF
  refine ⟨I,hc,?_⟩
  intro A B n e hab ha hb p y fixed
  exact hi (Fin n → Fin B) _ (fun i => word_injective hab ha hb (p i) (y i)) fixed

end ExactProfiles.Walk

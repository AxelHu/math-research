import CutOverlaps.StopMean

/-! Explicit dependence of the error on the duration and on
the maximum number of levels seen at one endpoint. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Continuations
open Phase

variable {A 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {g : A → 𝕜 → 𝕜} {Z : Set 𝕜} {p : Process A}
    {a b D : ℕ} {κ β η ε : ℝ} {E G : Set (Path A)}

theorem fixed_window (mE : MeasurableSet E) (small : p.law.real E ≤ ε*η)
    (supply : ∀ x : Path A, ∀ i : ℕ, shift i x ∉ E → p.good a κ (block 0 i x))
    (often : ∀ x ∈ G, Sparse E η x)
    (slow : ∀ x : Path A, Drop (scale g Z x) D) (pos : 0 ≤ β)
    (U : Finset ℕ) (start : ∀ x : Path A, ∀ u ∈ U, β*period u < scale g Z x 0)
    (done : ∀ x : Path A, ∀ u ∈ U, scale g Z x b ≤ β*period u) :
    (∫ x, ((failures p a κ (scale g Z x) β U x).card:ℝ) ∂p.law) ≤
      ε * (D * ((b+1:ℕ):ℝ) * η) ∧
    ∀ x ∈ G, ((failures p a κ (scale g Z x) β U x).card:ℝ) ≤ D * ((b+1:ℕ):ℝ) * η := by
  refine ⟨(mean_failures mE supply slow pos U start done).trans ?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (D:ℝ)*((b+1:ℕ):ℝ))).trans_eq ?_
    ring
  exact fun x hx => (failed_le p a κ U (start x) (done x) x).trans
    ((often x hx).budget supply (slow x) pos b U)

theorem choose_frequency (B D : ℕ) {δ : ℝ} (tiny : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ L : ℕ,
      D * ((B*(L+1)+1:ℕ):ℝ) * η ≤ ((L+1:ℕ):ℝ) * δ := by
  let C : ℝ := (D+1:ℕ) * ((B+1:ℕ):ℝ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨δ/C,div_pos tiny hC,?_⟩
  intro L
  have est : D * ((B*(L+1)+1:ℕ):ℝ) ≤ ((L+1:ℕ):ℝ) * C := by
    unfold C
    push_cast
    rw [show ((L:ℝ)+1)*((D+1)*((B:ℝ)+1)) = ((D:ℝ)+1)*((B+1)*(L+1)) by ring]
    exact mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right est (div_pos tiny hC).le).trans_eq ?_
  rw [mul_assoc, mul_div_cancel₀ _ hC.ne']

end CutOverlaps.Continuations

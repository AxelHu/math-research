import CutOverlaps.GroupGainCopies

/-! A column is a random integer indexed by a visible label and a
hidden sample. The sum is formed after discretising each column,
so the entropy is exactly monotone under append. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.GroupGain

variable {S B : Type*}
  [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  (P : Measure S) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]
  (r : S → B → ℤ)

def total {n : ℕ} (s : Fin n → S) (x : Fin n → B) := ∑ i, r (s i) (x i)

def rate (n : ℕ) := ∫ s, cost (copies Q n) (total r s) ∂(copies P n)

omit [MeasurableSingletonClass S] [Finite S] [IsProbabilityMeasure P] in
theorem rate_nonneg (n : ℕ) : 0 ≤ rate P Q r n :=
  integral_nonneg fun _ => cost_nonneg _ _

theorem rate_add (m n : ℕ) : rate P Q r (m+n) =
    ∫ s, ∫ t, joined (copies Q m) (copies Q n) (total r s) (total r t)
      ∂(copies P n) ∂(copies P m) := by
  unfold rate
  rw [← pull_mean _ _ (append_preserving P m n),integral_prod _ Integrable.of_finite]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [← cost_map _ _ (append_preserving Q m n)]
  unfold joined
  congr 1
  funext z
  unfold total append
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem rate_mono : Monotone (rate P Q r) := by
  intro m n hmn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [rate_add]
  unfold rate
  refine integral_mono Integrable.of_finite Integrable.of_finite fun s => ?_
  exact le_trans (by simp : cost (copies Q m) (total r s) ≤
    ∫ _ : Fin k → S, cost (copies Q m) (total r s) ∂copies P k)
    (integral_mono Integrable.of_finite Integrable.of_finite fun _ => joined_ge _ _ _ _)

theorem rate_succ (m : ℕ) : rate P Q r (m+1) =
    ∫ s, ∫ a, joined (copies Q m) Q (total r s) (r a) ∂P ∂(copies P m) := by
  rw [rate_add]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  dsimp only
  rw [← pull_mean _ _ (one_preserving P)]
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  dsimp only
  unfold joined
  rw [← cost_map _ _ ((MeasurePreserving.id (copies Q m)).prod (one_preserving Q))]
  congr 1
  funext z
  simp [total]

end CutOverlaps.GroupGain

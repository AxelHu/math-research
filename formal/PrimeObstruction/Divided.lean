import PrimeObstruction.Diagonals

/-!
# Dividing a family along a diagonal

If fᵢ and fⱼ agree when the corresponding variables coincide, dividing
the differences with fₐ by Xᵢ − Xₐ leaves a family satisfying the same
condition on the remaining labels.
-/

noncomputable section
namespace PrimeObstruction

open MvPolynomial Finset

variable {σ R : Type*} [DecidableEq σ] [CommRing R]

/-- Compatibility along all pairwise diagonals in the given label set. -/
def Compatible (s : Finset σ) (f : σ → MvPolynomial σ R) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → merge i j (f i) = merge i j (f j)

variable {s : Finset σ} {f : σ → MvPolynomial σ R} {a : σ}

theorem Compatible.factor (hf : Compatible s f) (ha : a ∈ s) :
    ∃ g : σ → MvPolynomial σ R,
      ∀ i ∈ s.erase a, f i - f a = (X i - X a) * g i := by
  have h : ∀ i, ∃ r : MvPolynomial σ R, i ∈ s.erase a →
      f i - f a = (X i - X a) * r := by
    intro i
    by_cases hi : i ∈ s.erase a
    · obtain ⟨hia, his⟩ := mem_erase.mp hi
      have hd : X i - X a ∣ f i - f a := by
        apply (merge_eq_zero_iff i a _).mp
        rw [map_sub, hf i his a ha hia, sub_self]
      obtain ⟨r, hr⟩ := hd
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  exact Classical.axiomOfChoice h

variable [IsDomain R]

theorem Compatible.after_factor (hf : Compatible s f)
    {g : σ → MvPolynomial σ R} (hg : ∀ i ∈ s.erase a,
      f i - f a = (X i - X a) * g i) :
    Compatible (s.erase a) g := by
  intro i hi j hj hij
  obtain ⟨hia, his⟩ := mem_erase.mp hi
  obtain ⟨hja, hjs⟩ := mem_erase.mp hj
  have h := congrArg (merge i j) (hg i hi)
  have h' := congrArg (merge i j) (hg j hj)
  rw [map_sub, hf i his j hjs hij, map_mul, map_sub, merge_X, merge_X,
    if_pos rfl, if_neg hia.symm] at h
  rw [map_sub, map_mul, map_sub, merge_X, merge_X, if_neg hij.symm, if_neg hia.symm] at h'
  exact mul_left_cancel₀ (difference_ne_zero hja) (h.symm.trans h')

/-- Strict degree bounds impose vanishing at depth zero. -/
def Below (s : Finset σ) (f : σ → MvPolynomial σ R) (t : ℕ) : Prop :=
  ∀ i ∈ s, f i ≠ 0 → (f i).totalDegree < t

theorem Below.after_factor {t : ℕ} (hf : Below s f (t+1)) (ha : a ∈ s)
    {g : σ → MvPolynomial σ R} (hg : ∀ i ∈ s.erase a,
      f i - f a = (X i - X a) * g i) :
    Below (s.erase a) g t := by
  intro i hi hgi
  have ht : ∀ j ∈ s, (f j).totalDegree < t + 1 := by
    intro j hj
    by_cases hz : f j = 0
    · simp [hz]
    · exact hf j hj hz
  obtain ⟨hia, his⟩ := mem_erase.mp hi
  have hb := lt_of_le_of_lt (totalDegree_sub (f i) (f a))
    (max_lt (ht i his) (ht a ha))
  rw [hg i hi, totalDegree_mul_of_isDomain (difference_ne_zero hia) hgi,
    degree_difference hia] at hb
  omega

end PrimeObstruction

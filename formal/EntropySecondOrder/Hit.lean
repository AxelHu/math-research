import EntropySecondOrder.Sparse

/-!
# Detecting the event of a nonzero sum

The number N of nonzero terms gives two deterministic bounds.
Cancellation is allowed, including cancellation of many pairs.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

namespace Sparse

variable {n : ℕ} (q : Set.Ioo (0:ℝ) 1)

def hits (a : Labels n) : ℝ := ∑ i, (term i a : ℝ)^2

def event (a : Labels n) : ℝ := if subTotal univ a = 0 then 0 else 1

theorem digit_square {v : Fin 3} (hv : digit v ≠ 0) : (digit v:ℝ)^2 = 1 := by
  unfold digit at hv ⊢
  split_ifs at hv ⊢ <;> first | contradiction | norm_num

theorem term_once (a : Labels n) :
    (∀ i, term i a = 0) ∨ ∃ i, term i a ≠ 0 := by
  by_cases h : ∀ i, term i a = 0
  · exact .inl h
  exact .inr (not_forall.mp h)

theorem event_upper (a : Labels n) : event a ≤ hits a := by
  unfold event hits
  split
  · exact sum_nonneg (fun _ _ => sq_nonneg _)
  · next ha =>
    rcases term_once a with h | ⟨i,hi⟩
    · simp [subTotal,h] at ha
    rw [← show (term i a:ℝ)^2 = 1 from digit_square hi]
    exact single_le_sum (fun j _ => sq_nonneg (term j a : ℝ)) (mem_univ i)

theorem event_lower (a : Labels n) : 2*hits a - (hits a)^2 ≤ event a := by
  unfold event
  split
  · next ha =>
    rcases term_once a with h | ⟨i,hi⟩
    · simp [hits,h]
    have ht : ∃ j, j ≠ i ∧ term j a ≠ 0 := by
      by_contra! he
      unfold subTotal at ha
      rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => he j hj)] at ha
      exact hi ha
    obtain ⟨j,hj,hu⟩ := ht
    have h₂ : 2 ≤ hits a := by
      have h := sum_le_sum_of_subset_of_nonneg (f := fun k => (term k a : ℝ)^2)
        (subset_univ ({j,i} : Finset (Fin n))) (fun k _ _ => sq_nonneg _)
      rw [sum_pair hj,show (term i a:ℝ)^2 = 1 from digit_square hi,
        show (term j a:ℝ)^2 = 1 from digit_square hu,one_add_one_eq_two] at h
      exact h
    nlinarith only [h₂]
  · nlinarith only [sq_nonneg (hits a-1)]

end Sparse
end EntropySecondOrder.Example

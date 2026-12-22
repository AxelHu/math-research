import EntropySecondOrder.Hit

/-!
# First and second moments of the number of nonzero terms
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

namespace Sparse

variable {n : ℕ} (q : Set.Ioo (0:ℝ) 1)

theorem pair_bound (i j : Fin n) :
    (∑ a, (law q n).p a * ((term i a:ℝ)^2 * (term j a:ℝ)^2)) ≤
      (q:ℝ)^2 + if i = j then (q:ℝ) else 0 := by
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    have ht (a : Labels n) : (term i a:ℝ)^2 * (term i a:ℝ)^2 = (term i a:ℝ)^2 := by
      by_cases h : term i a = 0
      · simp [h]
      rw [show (term i a:ℝ)^2 = 1 from digit_square h, one_mul]
    simp_rw [ht,term_square]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h := separate q {i} j (by simpa using Ne.symm he)
    (fun x y => (x:ℝ)^2 * (y:ℝ)^2)
  have he' : subTotal {i} = term i := by ext; simp [subTotal]
  have hs (a : Labels n) :
      (∑ b, (law q n).p b * ((term i a:ℝ)^2 * (term j b:ℝ)^2)) =
      (term i a:ℝ)^2 * q := by
    conv_rhs => rw [← term_square q j]
    rw [mul_sum]
    exact sum_congr rfl fun b _ => mul_left_comm _ _ _
  rw [he'] at h
  rw [h,if_neg he,add_zero]
  simp_rw [hs,← mul_assoc,← sum_mul,term_square]
  exact (sq _).ge

theorem hits_mean (n : ℕ) : (∑ a, (law q n).p a * hits a) = n*(q:ℝ) := by
  simp only [hits,mul_sum]
  rw [sum_comm]
  simp only [term_square,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem hits_second (n : ℕ) :
    (∑ a, (law q n).p a * (hits a)^2) ≤ n*(q:ℝ) + (n*(q:ℝ))^2 := by
  have row (i : Fin n) :
      (∑ a, (law q n).p a * ((term i a:ℝ)^2 * hits a)) ≤ n*(q:ℝ)^2 + q := by
    simp only [hits,mul_sum]
    rw [sum_comm]
    apply (sum_le_sum fun j _ => pair_bound q i j).trans
    simp [sum_add_distrib]
  calc
    _ = ∑ i, ∑ a, (law q n).p a * ((term i a:ℝ)^2 * hits a) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum,← sum_mul]
      exact congrArg ((law q n).p a * ·) (sq (hits a))
    _ ≤ ∑ _i : Fin n, (n*(q:ℝ)^2 + q) := sum_le_sum fun i _ => row i
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

def chance (n : ℕ) : ℝ := ∑ a, (law q n).p a * event a

theorem chance_bound (n : ℕ) :
    n*(q:ℝ)*(1-n*(q:ℝ)) ≤ chance q n ∧ chance q n ≤ n*(q:ℝ) := by
  constructor
  · have h := sum_le_sum (s := univ) fun a _ =>
      mul_le_mul_of_nonneg_left (event_lower a) ((law q n).pos a).le
    simp only [mul_sub, mul_left_comm ((law q n).p _) (2:ℝ),sum_sub_distrib,
      ← mul_sum,hits_mean] at h
    unfold chance
    linarith only [h, hits_second q n]
  · exact (sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (event_upper a) ((law q n).pos a).le).trans_eq (hits_mean q n)

end Sparse
end EntropySecondOrder.Example

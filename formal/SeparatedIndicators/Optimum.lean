import SeparatedIndicators.Energy

/-!
A finite certificate for the obstacle minimum. A second feasible
multiplier sequence costs at least the squared separation of the
two load vectors more. The primal witness has the same value.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle
open Finset

theorem variational {n : ℕ} {t : ℝ} {α β : ℕ → ℝ}
    (B : ℕ → ℝ) (ha : α 0 = 0) (hb : β 0 = 0)
    (han : α n = 0) (hbn : β n = 0)
    (h : ∀ i < n, 0 ≤
      (β (i+1)-α (i+1)) * (t*field B t α i-field B t α (i+1))) :
    (∑ i ∈ range n, (field B t β i-field B t α i)^2) + energy n B t α ≤
      energy n B t β := by
  let d (i : ℕ) := β i-α i
  have h0 : d 0 = 0 := by simp [d,ha,hb]
  have hn : d n = 0 := by simp [d,han,hbn]
  have hh : 0 ≤ ∑ i ∈ range n, field B t α i*(t*d (i+1)-d i) := by
    rw [by_parts _ _ h0 hn]
    exact sum_nonneg (fun i hi => h i (mem_range.mp hi))
  have he : energy n B t β =
      (∑ i ∈ range n, (field B t β i-field B t α i)^2) + energy n B t α +
       2*∑ i ∈ range n, field B t α i*(t*d (i+1)-d i) := by
    rw [energy,energy,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by unfold field d; ring)
  linarith only [hh,he]

theorem box_minimum {n : ℕ} {t : ℝ} {α β A : ℕ → ℝ}
    (B : ℕ → ℝ) (ha : α 0 = 0) (hb : β 0 = 0)
    (han : α n = 0) (hbn : β n = 0)
    (hf : ∀ i < n, 0 ≤ β (i+1) ∧ β (i+1) ≤ A (i+1))
    (hl : ∀ i < n, 0 < α (i+1) →
      t*field B t α i ≤ field B t α (i+1))
    (hu : ∀ i < n, α (i+1) < A (i+1) →
      field B t α (i+1) ≤ t*field B t α i) :
    (∑ i ∈ range n, (field B t β i-field B t α i)^2) + energy n B t α ≤
      energy n B t β := by
  refine variational B ha hb han hbn ?_
  intro i hi
  rcases lt_trichotomy (β (i+1)) (α (i+1)) with h | h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
      (sub_nonpos.mpr (hl i hi ((hf i hi).1.trans_lt h)))
  · rw [h,sub_self,zero_mul]
  · exact mul_nonneg (sub_nonneg.mpr h.le)
      (sub_nonneg.mpr (hu i hi (h.trans_le (hf i hi).2)))

theorem witness {n : ℕ} {t : ℝ} {α B z u : ℕ → ℝ}
    (ha : α 0 = 0) (han : α n = 0)
    (hf : ∀ i < n, z i = field B t α i)
    (hc : ∀ i < n, α (i+1)*(z (i+1)-t*z i) = (B i-1)*u i) :
    ∑ i ∈ range n, (B i*z i-(B i-1)*u i) = ∑ i ∈ range n, (z i)^2 := by
  have he : ∑ i ∈ range n, (z i)^2 =
      (∑ i ∈ range n, B i*z i) + ∑ i ∈ range n, z i*(t*α (i+1)-α i) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hf i (mem_range.mp hi),field]
    ring
  rw [he,by_parts _ _ ha han,sum_sub_distrib,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  linarith only [hc i (mem_range.mp hi)]

end SeparatedIndicators.Obstacle

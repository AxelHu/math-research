import EntropySecondOrder.Splice

/-!
# Matching the dilation for each factor

Terms of zero power are retained with tilted weight zero. This also
handles zero original weights and does not need an auxiliary index set.
-/

noncomputable section
open Real Finset

namespace EntropySecondOrder

variable {J : Type*} [Fintype J] {w u : J → ℝ} {b : ℝ}

theorem normalize (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, 0 ≤ u j)
    (hb : ∀ j, u j ≤ b) (hp : 0 ≤ b) (h : b < ∑ j, w j * u j) :
    ∃ p s : J → ℝ,
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, 0 ≤ s j) ∧
      (∀ j, p j * exp (2*s j) ≤ w j) ∧
      (∀ j, 0 < p j → b < exp (2*s j)*u j) := by
  let K := ∑ j, w j * u j
  have hk : 0 < K := hp.trans_lt h
  let p := fun j => (w j * u j)/K
  let s := fun j => log (K/u j)/2
  have he (j : J) (h₀ : 0 < u j) : exp (2*s j) = K / u j := by
    unfold s
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log (div_pos hk h₀)]
  refine ⟨p,s,fun j => div_nonneg (mul_nonneg (hw j) (hu j)) hk.le,?_,?_,?_,?_⟩
  · unfold p
    rw [← sum_div,div_self hk.ne']
  · intro j
    rcases (hu j).eq_or_lt with h₀|h₀
    · simp [s, ← h₀]
    exact div_nonneg (log_nonneg ((one_le_div h₀).mpr ((hb j).trans h.le))) (by norm_num)
  · intro j
    rcases (hu j).eq_or_lt with h₀|h₀
    · simpa [p, ← h₀] using hw j
    rw [he j h₀]
    unfold p
    exact le_of_eq (by field_simp)
  · intro j hj
    have h₀ : 0 < u j := (hu j).lt_of_ne fun hn => by simp [p, ← hn] at hj
    rw [he j h₀,div_mul_cancel₀ _ h₀.ne']
    exact h

theorem strict_average {p v : J → ℝ} {x : ℝ} (hp : ∀ j, 0 ≤ p j)
    (ht : ∑ j, p j = 1) (hv : ∀ j, 0 < p j → x < v j) :
    x < ∑ j, p j * v j := by
  obtain ⟨i,hip⟩ : ∃ i, 0 < p i := by
    by_contra! h
    have he : (∑ j, p j) ≤ 0 := sum_nonpos (fun j _ => h j)
    exact zero_lt_one.not_ge (ht ▸ he : (1:ℝ) ≤ 0)
  calc
    x = ∑ j, p j * x := by rw [← sum_mul,ht,one_mul]
    _ < ∑ j, p j * v j := by
      refine sum_lt_sum ?_ ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hv i hip) hip⟩
      intro j _
      rcases (hp j).eq_or_lt with hj|hj
      · simp [← hj]
      exact (mul_lt_mul_of_pos_left (hv j hj) hj).le

end EntropySecondOrder

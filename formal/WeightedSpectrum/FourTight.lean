import WeightedSpectrum.FourLimits

/-! A supporting tilt at the exact finite optimum. It has positive
entropy coefficient whenever the capped optimum is below one. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open Finset
open Affine (shannon duration score)

variable (S : System) (p : Law)

theorem tight_test {n : ℕ} (hn : 0 < n) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      S.testSum p n (S.strong p n) x = 1 ∧
      score (S.products n) (Dual.tilted (S.products n) (S.reference p n) (S.strong p n) x)
        (S.reference p n) = S.strong p n := by
  let s := S.strong p n
  let T := S.products n
  let v := S.reference p n
  have ht := S.products_nonempty n
  obtain ⟨x,hx,hs⟩ := Dual.supporting ht v s
  let u := Dual.tilted T v s x
  have hpos : ∀ g, 0 < u g := Dual.tilted_pos ht _ _ x
  have hd : 0 < duration T u := by
    refine sum_pos (fun g hg => ?_) ht
    obtain ⟨hl,hr⟩ := S.product_contraction hn hg
    exact mul_pos (hpos g) (neg_pos.mpr (Real.log_neg hl hr))
  have hle : score T u v ≤ s :=
    (S.strong_maximum p hn).2 (S.to_values p (fun g => (hpos g).le) (Dual.tilted_sum ht _ _ x))
  have heq : duration T u * (score T u v - s) = (x+1/16) * Real.log (S.testSum p n s x) :=
    (Dual.score_eq_balance v s hd hs).trans (Dual.identity ht v s hx.1)
  have hge : 1 ≤ S.testSum p n s x := S.strong_test_lower p hn le_rfl hx
  have hsum : S.testSum p n s x = 1 := by
    refine hge.eq_or_lt.elim Eq.symm ?_
    intro h
    have h0 : 0 < x + 1/16 := by linarith [hx.1]
    exact False.elim ((mul_pos h0 (Real.log_pos h)).not_ge
      (heq.symm.le.trans (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hle))))
  rw [hsum,Real.log_one,mul_zero] at heq
  exact ⟨x,hx,hsum,sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hd.ne')⟩

theorem zero_test {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s < 1) :
    1 < S.testSum p n s 0 := by
  rw [← S.reference_total p n]
  refine sum_lt_sum_of_nonempty (S.products_nonempty n) (fun g hg => ?_)
  obtain ⟨hr,hr'⟩ := S.product_contraction hn hg
  have hp := S.reference_pos p hg
  rw [Dual.power_form hp hr]
  have ht := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr'
    (show (s+0-1)/(0+1/16) < 0 by exact div_neg_of_neg_of_pos (by linarith) (by norm_num))
  rw [show (1/16:ℝ)/(0+1/16) = 1 by norm_num, Real.rpow_one]
  exact lt_mul_of_one_lt_right hp ht

theorem positive_tight_test {n : ℕ} (hn : 0 < n) (hs : S.strong p n < 1) :
    ∃ x ∈ Set.Ioc (0:ℝ) 1, S.testSum p n (S.strong p n) x = 1 := by
  obtain ⟨x,hx,he,_⟩ := S.tight_test p hn
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2⟩,he⟩
  rintro rfl
  exact (S.zero_test p hn hs).ne' he

end WeightedSpectrum.Four.System

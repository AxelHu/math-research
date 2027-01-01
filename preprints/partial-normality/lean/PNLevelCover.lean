import PNHistory

/-! # Quantitative superlevel cover without a word-count asymptotic -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

namespace Noise

variable {b : ℕ} (D : Noise b)

/-- No separation among the possible nearest-integer histories is needed. -/
theorem level_cover (hb : 1 < b) (p n : ℕ) {h : ℝ} (hh : 0 < h) :
    ∃ s : Finset ℤ,
      s.card * h^(2*p) ≤ 2 * (1+(2*b+2)*D.q^p)^n ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → h ≤ D.test (n+1) x →
        ∃ z ∈ s, |(b:ℝ)^n*x-z| ≤ 1/2 := by
  let T := D.history hb p n
  let keep := T.paths.filter (fun i => h^(2*p) ≤ T.cost i)
  refine ⟨keep.image T.last,?_,?_⟩
  · have count : ((keep.image T.last).card:ℝ) ≤ (keep.card:ℝ) :=
      by exact_mod_cast card_image_le
    refine (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ h^(2*p))).trans ?_
    have le : ∑ _i ∈ keep, h^(2*p) ≤ ∑ i ∈ keep, T.cost i :=
      sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    rw [sum_const,nsmul_eq_mul] at le
    refine le.trans ((sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun i _ _ => T.nn i)).trans ?_)
    exact T.total.le
  · intro x hx hx' large
    obtain ⟨i,hi,hl,hc⟩ := T.covers x hx hx'
    have prev := large.trans (D.test_mono x (Nat.le_succ n))
    have keepi : i ∈ keep := by
      apply mem_filter.mpr
      refine ⟨hi,le_trans ?_ hc⟩
      rw [score, pow_mul, sq]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul prev large hh.le (D.test_nonneg _ _)) p
    refine ⟨T.last i,mem_image_of_mem T.last keepi,?_⟩
    rw [hl]
    exact center_le _

end Noise

end Normality

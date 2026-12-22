import EntropySecondOrder.VariancePower

/-!
# Two alternative powers in the final remark of Section 4

On the low branch the required ratio comparison is a polynomial
identity. On the high branch the ratio is constant.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ} (D : RealData w H L)

private theorem majorized {f : ℝ → ℝ} (hf : ∀ x, 1 ≤ x → 0 ≤ f x)
    (h : ∀ x y, 1 ≤ x → x ≤ y → f x * splice 64 y ≤ f y * splice 64 x)
    (hz : f 1 = 0) (hb : sumPower w L 64 ≤ splice 64 (exp H))
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ L j) (hy : ∀ j, L j ≤ H) (hp : 0 ≤ H) :
    (∑ j, w j * f (exp (L j))) ≤ f (exp H) := by
  rcases hp.eq_or_lt with h₀|h₀
  · have e (j) := (ha j).antisymm ((hy j).trans h₀.ge)
    simp [← e,← h₀,hz]
  apply le_of_mul_le_mul_right _ (splice_pos (by norm_num : (1:ℝ)<64) (one_lt_exp_iff.mpr h₀))
  rw [sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (hf _ (one_le_exp_iff.mpr hp)))
  rw [sumPower,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc,mul_left_comm (f _)]
  exact mul_le_mul_of_nonneg_left
    (h _ _ (one_le_exp_iff.mpr (ha j)) (exp_le_exp.mpr (hy j))) (hw j)

private theorem two_choices (x y a b : ℝ) (hx : 1 ≤ x) (hy : x ≤ y)
    (ha : 0 ≤ a) (ht : a ≤ (x-1)^2)
    (he : a*(y-1)^2 ≤ b*(x-1)^2) :
    max a (x^2-64)*splice 64 y ≤ max b (y^2-64)*splice 64 x := by
  have hs : 0 ≤ splice 64 x := by
    rw [← splice_one (by norm_num : (1:ℝ)≤64)]
    exact (splice_increasing (by norm_num)).monotoneOn Set.self_mem_Ici hx hx
  rcases le_or_gt y 64 with h|h
  · rw [splice_low (hy.trans h),splice_low h, max_mul_of_nonneg _ _ (sq_nonneg _)]
    refine max_le (he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have hu := mul_nonneg (sub_nonneg.mpr hy)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h))
        (mul_nonneg (sub_nonneg.mpr (hx.trans hy)) (sub_nonneg.mpr (hy.trans h))))
    linarith only [hu]
  have hm : max a (x^2-64) * 63 ≤ 64 * splice 64 x := by
    rw [max_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 63)]
    rcases le_total x 64 with k|k
    · rw [splice_low k]
      exact max_le (by linarith only [ht,ha]) (by linarith only [sq_nonneg (x-64)])
    rw [splice_high (by norm_num) k]
    exact max_le (by linarith only [ht,k]) (by linarith)
  have hg : 0 < y^2 - 64 := by nlinarith only [h]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right b _) hs)
  rw [splice_high (by norm_num) h.le]
  linarith only [mul_le_mul_of_nonneg_right hm hg.le]

include D in
theorem alternatives (h : sumPower w L 64 ≤ splice 64 (exp H)) :
    (∑ j, w j * max 0 ((exp (L j))^2 - 64)) ≤ max 0 ((exp H)^2 - 64) ∧
    (∑ j, w j * max ((exp (L j)-1)^2) ((exp (L j))^2 - 64)) ≤
      max ((exp H-1)^2) ((exp H)^2 - 64) := by
  have hn := fun j => profile_nonnegative (D.part j)
  constructor
  · refine majorized (f := fun x => max 0 (x^2-64)) (fun _ _ => le_max_left _ _)
      ?_ (by norm_num) h D.weight hn D.part_le (profile_nonnegative D.full)
    exact fun x y hx hy => two_choices x y 0 0 hx hy le_rfl (sq_nonneg _) (by simp)
  · refine majorized (f := fun x => max ((x-1)^2) (x^2-64))
      (fun _ _ => (sq_nonneg _).trans (le_max_left _ _))
      ?_ (by norm_num) h D.weight hn D.part_le (profile_nonnegative D.full)
    exact fun x y hx hy => two_choices x y _ _ hx hy (sq_nonneg _)
      le_rfl (mul_comm _ _).le

open EntropyIncrements.Gauss.Factors

universe u v
variable {G : Type v} [AddCommGroup G] [IsAddTorsionFree G]
    {F : J → Factor.{u} G} {j₀ : J}

theorem variance_alternatives (h : Criterion F j₀ w) :
    (∑ j, w j * max 0 ((exp (F j).L)^2-64)) ≤ max 0 ((exp (F j₀).H)^2-64) ∧
    (∑ j, w j * max ((exp (F j).L-1)^2) ((exp (F j).L)^2-64)) ≤
      max ((exp (F j₀).H-1)^2) ((exp (F j₀).H)^2-64) := by
  obtain ⟨A,_⟩ := h.realization.2
  exact alternatives A (variance_splice h (by norm_num))

end EntropySecondOrder

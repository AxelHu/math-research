import CutOverlaps.HistoryJetParts

/-! A real chain rule estimate with the leading term subtracted.
Only the first derivative of the outer map multiplies the unknown
derivative of highest order. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}

theorem chain (hg : AnalyticAt ℝ g (f x)) (hf : AnalyticAt ℝ f x)
    (hn : 0 < n) (hM : 1 ≤ M) (hv : v ∈ Icc (0:ℝ) 1) (hV : 0 ≤ V)
    (large : ∀ j, 1 < j → j ≤ n → |iteratedDeriv j g (f x)| ≤ V)
    (small : ∀ j, 0 < j → j < n → |iteratedDeriv j f x| ≤ M*v) :
    |iteratedDeriv n (g ∘ f) x - deriv g (f x) * iteratedDeriv n f x| ≤
      factor n M * V * v^2 := by
  let r (t : ℝ) := g t - deriv g (f x) * t
  have ar : AnalyticAt ℝ r (f x) := hg.sub (analyticAt_const.mul analyticAt_id)
  have lead : deriv r (f x) = 0 := by
    have z := hg.differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id (f x)).const_mul (deriv g (f x)))
    exact z.deriv.trans (by simp)
  have eq : iteratedDeriv n (r ∘ f) x =
      iteratedDeriv n (g ∘ f) x - deriv g (f x) * iteratedDeriv n f x := by
    change iteratedDeriv n (fun y => (g ∘ f) y - deriv g (f x) * f y) x = _
    rw [iteratedDeriv_fun_sub (g := fun y => deriv g (f x) * f y) (hg.comp hf).contDiffAt
      (analyticAt_const.mul hf).contDiffAt,iteratedDeriv_const_mul_field]
  rw [←eq,iteratedDeriv_comp_eq_sum_orderedFinpartition
    (ar.contDiffAt (n := n)) hf.contDiffAt le_rfl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let U := V * (M^n * v^2)
  have nn : 0 ≤ U := mul_nonneg hV
    (mul_nonneg (pow_nonneg (zero_le_one.trans hM) n) (sq_nonneg v))
  have part (c : OrderedFinpartition n) :
    |iteratedDeriv c.length r (f x) * ∏ i, iteratedDeriv (c.partSize i) f x| ≤ U := by
    by_cases one : c.length = 1
    · rw [abs_mul,show iteratedDeriv c.length r (f x) = 0 by
        rw [one,iteratedDeriv_one,lead],abs_zero,zero_mul]
      exact nn
    have two : 1 < c.length := lt_of_le_of_ne (c.length_pos hn) (Ne.symm one)
    have e : iteratedDeriv c.length r (f x) = iteratedDeriv c.length g (f x) := by
      change iteratedDeriv c.length (fun t => g t - deriv g (f x) * id t) (f x) = _
      rw [iteratedDeriv_fun_sub (g := fun y => deriv g (f x) * id y) hg.contDiffAt
        (analyticAt_const.mul analyticAt_id).contDiffAt,
        iteratedDeriv_const_mul_field _ id,iteratedDeriv_id,if_neg (c.length_pos hn).ne',
        if_neg one,mul_zero,sub_zero]
    rw [abs_mul,e]
    exact mul_le_mul (large _ two c.length_le) (product c two hM hv small) (abs_nonneg _) hV
  refine (Finset.sum_le_sum (fun c _ => part c)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold U factor
  ring

end CutOverlaps.History.Jet

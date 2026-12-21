import CutOverlaps.Floor

/-!
# Choosing one rate before the prediction window is set

First fix the floor on most contexts. Then choose the smoothing error,
and only at the end take a sufficiently long context.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace CutOverlaps

variable {α : Type*} [Fintype α] {q : α → ℝ}

lemma IsRow.le (h : IsRow q) (a : α) : q a ≤ 1 := by
  rw [← h.2]
  exact single_le_sum (fun i _ => h.1 i) (mem_univ a)

lemma price {ε d r : ℝ} (pos : ∀ a, 0 < q a)
    (he : 0 < ε) (hd : 0 < d) (sd : d ≤ 1) (nr : 0 ≤ r) (sr : r < 1) :
    ∃ c l K : ℝ, 0 < c ∧ 0 < l ∧ l ≤ 1 ∧ 0 ≤ K ∧
      (∀ a, 1+l ≤ K*(l*q a)) ∧
      0 ≤ 1-d/2+d/2*r ∧ 1-d/2+d/2*r ≤ Real.exp (-(4*c)) ∧
      l/c < ε/2 := by
  let θ := 1-d/2+d/2*r
  have t0 : 0 < θ := by unfold θ; nlinarith
  have t1 : θ < 1 := by unfold θ; nlinarith
  let c := -Real.log θ / 4
  have hc : 0 < c := div_pos (neg_pos.mpr (Real.log_neg t0 t1)) (by norm_num)
  let l := min 1 (ε*c/4)
  have hl : 0 < l := lt_min (by norm_num) (by positivity)
  let K := ∑ a, (1+l)/(l*q a)
  have km (a : α) : 0 ≤ (1+l)/(l*q a) := by have := pos a; positivity
  refine ⟨c,l,K,hc,hl,min_le_left _ _,sum_nonneg (fun a _ => km a),?_,t0.le,?_,?_⟩
  · intro a
    rw [← div_le_iff₀ (mul_pos hl (pos a))]
    exact single_le_sum (fun i _ => km i) (mem_univ a)
  · rw [show -(4*c) = Real.log θ by unfold c; ring, Real.exp_log t0]
  · rw [div_lt_iff₀ hc]
    exact (min_le_right _ _).trans_lt (by nlinarith)

lemma late_cost {ε c l K b : ℝ} {err : ℕ → ℝ} (hz : Tendsto err atTop (𝓝 0))
    (hl : l/c < ε/2) (hb : b < ε/8) :
    ∀ᶠ n in atTop, (l+K*err n)/c + 4*b < ε := by
  have tr : Tendsto (fun n => (l+K*err n)/c + 4*b) atTop (𝓝 (l/c+4*b)) := by
    simpa only [mul_zero,add_zero] using
      (((hz.const_mul K).const_add l).div_const c).add_const (4*b)
  exact tr.eventually_lt_const (by linarith)

end CutOverlaps

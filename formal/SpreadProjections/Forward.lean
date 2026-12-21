import SpreadProjections.Telescope

/-! A single entropy budget pays for the tilt and for unstable visits. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections

open Real

namespace Tilt

variable {Ω H : Type*} [Fintype Ω] {J : ℕ} (D : Tilt Ω H J)

variable [Fintype H] (hd : 0 < D.delta)

theorem path_cost {B ε : ℝ} (hb : ∀ x, D.A J x ≤ B) (he : 0 < ε)
    {x} (hx : 0 < (D.law hd).w x) :
    log ((D.law hd).w x / D.μ.w x) +
      log (1+ε) * count (range J) (fun i => D.unstable ε i x) ≤ log (B/D.delta) := by
  obtain ⟨hp,hw⟩ := D.positive_path hd hx
  have ha := (D.telescope le_rfl hw).2.1
  have hpen (i) (hi : i ∈ range J) : 0 < D.penalty i x :=
    zero_lt_one.trans_le (D.penalty_ge (mem_range.mp hi) (ha i (mem_range.mp hi).le))
  have hcost : log (1+ε) * count (range J) (fun i => D.unstable ε i x) ≤
      log (∏ i ∈ range J, D.penalty i x) := by
    rw [count, mul_sum, log_prod (fun i hi => (hpen i hi).ne')]
    refine sum_le_sum fun i hi => ?_
    by_cases hu : D.unstable ε i x
    · rw [mark, if_pos hu, mul_one]
      exact log_le_log (by positivity) (D.unstable_penalty (ha i (mem_range.mp hi).le) hu)
    · rw [mark, if_neg hu, mul_zero]
      exact log_nonneg (D.penalty_ge (mem_range.mp hi) (ha i (mem_range.mp hi).le))
  refine (add_le_add le_rfl hcost).trans ?_
  rw [← log_mul (div_pos hx hp).ne' (prod_pos hpen).ne', D.density_telescope hd hx]
  exact log_le_log (div_pos (ha J le_rfl) hd) (div_le_div_of_nonneg_right (hb x) hd.le)

/-- This adds the two costs before applying the uniform A_J bound. -/
theorem budget {B ε : ℝ} (hb : ∀ x, D.A J x ≤ B) (he : 0 < ε) :
    (D.law hd).kl D.μ + log (1+ε) * (∑ i ∈ range J, (D.law hd).mass (D.unstable ε i)) ≤
      log (B / D.delta) := by
  rw [Law.kl, ← Law.ev_count, ← Law.ev_scale, ← Law.ev_add,
    ← (D.law hd).ev_const (log (B / D.delta))]
  exact (D.law hd).ev_mono (fun _ hx => D.path_cost hd hb he hx)

theorem instability_sum {B ε : ℝ} (hb : ∀ x, D.A J x ≤ B) (he : 0 < ε) :
    (∑ i ∈ range J, (D.law hd).mass (D.unstable ε i)) ≤ log (B / D.delta) / log (1+ε) := by
  rw [le_div_iff₀ (log_pos (by linarith : 1 < 1+ε))]
  linarith [D.budget hd hb he, (D.law hd).kl_nonneg D.μ (D.ac hd)]

end Tilt

end SpreadProjections

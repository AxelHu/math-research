import CommonStates.TailCount

/-!
# The mass of a positive atom from the centered weak second moment
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]

namespace Density

variable {e : Experiment Ω S} (d : Density e)

def CenteredTail (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ^ 2 * e.q.real {x | t < |d.h x - 1|} ≤ C

theorem centered_nonneg {C : ℝ} (h : d.CenteredTail C) : 0 ≤ C :=
  le_trans (mul_nonneg (sq_nonneg _) measureReal_nonneg) (h 1 (by norm_num))

variable [MeasurableSingletonClass S]

theorem centered_deficit (s : S) :
    e.mass s - e.mass s ^ 2 ≤ ∫ x in e.cell s, |d.h x - 1| ∂e.q := by
  calc
    _ = ∫ x in e.cell s, d.h x - 1 ∂e.q := by
      rw [integral_sub d.integrable.integrableOn (integrable_const _),
        d.cell_integral, setIntegral_const, e.mass_cell_q, smul_eq_mul, mul_one]
    _ ≤ _ := le_trans (le_abs_self _) abs_integral_le_integral_abs

theorem centered_estimate {C : ℝ} (h : d.CenteredTail C) {R : ℝ} (hR : 0 < R)
    (s : S) : e.mass s - e.mass s ^ 2 ≤ R * e.mass s ^ 2 + C / R := by
  have hi : Integrable (fun x => |d.h x - 1|) e.q :=
    (d.integrable.sub (integrable_const _)).abs
  have hb := integral_le_cutoff_of_tail hi
    (Eventually.of_forall (fun x => abs_nonneg _)) (e.cell s) hR
    (fun t htt => h t (hR.trans htt))
  rw [e.mass_cell_q] at hb
  exact (d.centered_deficit s).trans hb

theorem centered_state_sq {C : ℝ} (h : d.CenteredTail C)
    (s : S) (hs : 0 < e.mass s) : (1 - e.mass s) ^ 2 ≤ 4 * C := by
  have hs1 : e.mass s ≤ 1 := measureReal_le_one
  rcases lt_or_eq_of_le hs1 with hl | he
  · have hpos : 0 < 1 - e.mass s := sub_pos.mpr hl
    have hb := d.centered_estimate h
      (show 0 < (1 - e.mass s) / (2 * e.mass s) by positivity) s
    field_simp at hb
    nlinarith
  · rw [he, sub_self, zero_pow (by decide)]
    exact mul_nonneg (by norm_num) (d.centered_nonneg h)

theorem centered_state_min {C : ℝ} (h : d.CenteredTail C)
    (s : S) (hs : 0 < e.mass s) : 1 - 2 * Real.sqrt C ≤ e.mass s := by
  have hc := Real.sq_sqrt (d.centered_nonneg h)
  have hs2 := d.centered_state_sq h s hs
  nlinarith [Real.sqrt_nonneg C, show e.mass s ≤ 1 from measureReal_le_one]

theorem count_of_centered {C : ℝ} (hC : C < 1 / 4) (h : d.CenteredTail C) :
    e.positive.Finite ∧ (e.positive.ncard : ℝ) * (1 - 2 * Real.sqrt C) ≤ 1 := by
  have hs : Real.sqrt C < 1 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  apply e.count_of_bound (by linarith) zero_le_one
  intro s hs'
  rw [one_mul]
  exact d.centered_state_min h _ hs'

end Density

end CommonStates

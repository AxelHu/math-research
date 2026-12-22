import EntropySecondOrder.LatticeEntropy

/-!
# Width and the uniform limiting coefficient

Writing s = 1/u² lets u decrease to zero. The same estimates apply
to every number of independent perturbations.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

def width (u : ℝ) := 1/u^2

def excess (u : ℝ) := (1+2*u)*(1+u)^2/((1-u^2)*(2+u))

def factor (ε u : ℝ) := 2*π*(1+u^2)^2 * exp (2*(excess u + π*u^4*ε))

variable {u : ℝ}

theorem width_gt (hu : 0 < u) (h₁ : u < 1) : 1 < width u := by
  rw [width,one_lt_div (by positivity : 0 < u^2)]
  exact pow_lt_one₀ hu.le h₁ (by norm_num)

theorem width_pos (hu : 0 < u) : 0 < width u := by unfold width; positivity

theorem base_scale (hu : 0 < u) (h₁ : u < 1) :
    baseEntropy (width u) ≤ log (width u + 1) + excess u := by
  let s := width u
  have hs := width_pos hu
  have hs' : 0 < s-1 := sub_pos.mpr (width_gt hu h₁)
  have ht := tilt_pos hu
  apply (base_upper hs hu).trans
  refine add_le_add (log_le_log (partition_pos hs) (partition_bounds hs).2) ?_
  have hp : partition ((1+u)*s) / partition s ≤ ((1+u)*s+1)/(s-1) :=
    (div_le_div_of_nonneg_right
      (partition_bounds (show 0 < (1+u)*s by positivity)).2
      (partition_pos hs).le).trans
      (div_le_div_of_nonneg_left (by positivity) hs' (partition_bounds hs).1)
  refine (div_le_div_of_nonneg_right (sub_le_sub_right hp 1) ht.le).trans_eq ?_
  have hx : 0 < 1-u^2 := sub_pos.mpr (pow_lt_one₀ hu.le h₁ (by norm_num))
  unfold s width tilt excess
  field_simp
  ring

theorem factor_bound {ε h : ℝ} (hu : 0 < u) (h₁ : u < 1)
    (hh : h ≤ baseEntropy (width u) + beta (width u)*ε) :
    2 * beta (width u) * exp (2*h) ≤ factor ε u := by
  have hs := width_pos hu
  have hp := beta_pos hs
  have hh' := hh.trans (add_le_add_left (base_scale hu h₁) (beta (width u)*ε))
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2)))
    (mul_nonneg (by norm_num) hp.le)).trans_eq ?_
  rw [add_assoc,mul_add,exp_add,two_mul (log _),exp_add,exp_log (by positivity)]
  rw [show beta (width u) = π*u^4 by unfold beta width; field_simp]
  unfold width factor
  field_simp

theorem factor_limit (ε : ℝ) :
    Tendsto (factor ε) (𝓝[>] 0) (𝓝 (2*π*exp 1)) := by
  have h : ContinuousAt (factor ε) 0 := by
    unfold factor excess
    fun_prop (disch := norm_num)
  have he := h.continuousWithinAt (s := Set.Ioi 0)
  change Tendsto (factor ε) (𝓝[>] 0) (𝓝 (factor ε 0)) at he
  rw [show factor ε 0 = 2*π*exp 1 by norm_num [factor,excess]] at he
  exact he

end EntropySecondOrder.Example

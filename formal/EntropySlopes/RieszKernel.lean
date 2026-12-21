import EntropySlopes.NearSums
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The dyadic majorant for the Riesz kernel

The value at the diagonal is infinity. This is an inequality of
extended nonnegative real functions including that value.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace EntropySlopes

variable {Ω : Type*} {s r : ℝ}

def shell (R : Ω → ℝ) (s : ℝ) (n : ℕ) : Ω → ℝ≥0∞ :=
  {x | 2^n * R x ≤ 1}.indicator
    (fun _ => ENNReal.ofReal ((2:ℝ)^s * 2^(s*n)))

theorem shell_lower (hs : 0 < s) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ n : ℕ, 2^n * r ≤ 1 ∧ r^(-s) ≤ (2:ℝ)^s * 2^(s*n) := by
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near
    ((one_le_inv₀ hr).mpr hr') (show (1:ℝ) < 2 by norm_num)
  refine ⟨n,(le_div_iff₀ hr).mp (by simpa using hlo),?_⟩
  calc
    r^(-s) = (r⁻¹)^s := by rw [Real.inv_rpow hr.le,Real.rpow_neg hr.le]
    _ ≤ ((2:ℝ)^(n+1))^s := Real.rpow_le_rpow (by positivity) hhi.le hs.le
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      push_cast
      ring_nf

theorem kernel_le (R : Ω → ℝ) (hs : 0 < s) (x : Ω) (hr : 0 ≤ R x) :
    (ENNReal.ofReal (R x))^(-s) ≤ 1 + ∑' n, shell R s n x := by
  rcases hr.eq_or_lt with hz | hp
  · have h (n : ℕ) : (1:ℝ≥0∞) ≤ shell R s n x := by
      have hx : x ∈ {y | 2^n * R y ≤ 1} := by simp [← hz]
      rw [shell,Set.indicator_of_mem hx]
      apply ENNReal.one_le_ofReal.mpr
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hs.le)
        (Real.one_le_rpow (by norm_num) (by positivity))
    have hinf := ENNReal.tsum_le_tsum h
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hinf
    exact le_trans le_top (hinf.trans (le_add_self))
  rw [ENNReal.ofReal_rpow_of_pos hp]
  rcases le_total (R x) 1 with hsmall | hlarge
  · obtain ⟨n,hn,hu⟩ := shell_lower hs hp hsmall
    apply le_trans _ le_add_self
    apply le_trans _ (ENNReal.le_tsum (f := fun n => shell R s n x) n)
    rw [shell,Set.indicator_of_mem (show x ∈ {y | 2^n * R y ≤ 1} from hn)]
    exact ENNReal.ofReal_le_ofReal hu
  · apply le_trans _ le_self_add
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (Real.rpow_le_rpow_of_nonpos one_pos hlarge (neg_nonpos.mpr hs.le)).trans_eq
      (Real.one_rpow _)

end EntropySlopes

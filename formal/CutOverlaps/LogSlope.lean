import CutOverlaps.ClusterScale
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The disk radius exponent C can be chosen before the constants
in the pointwise derivative estimate. A later increase in the word
length absorbs those constants without changing the disk family. -/

noncomputable section
namespace CutOverlaps.Geometric
open Components

variable {q B C N : ℕ} {h t u : ℝ}

theorem slope_payment (n : 0 < N) (height : h ≤ magnitude (B*N))
    (bound : t ≤ magnitude q * h * magnitude (C*N))
    (nonneg : 0 ≤ u) (small : u ≤ tolerance (((q+B+C)*N:ℕ):ℝ)) :
    t*u ≤ 1 := by
  have qn : magnitude q ≤ magnitude (q*N) := magnitude_mono (Nat.le_mul_of_pos_right _ n)
  have pos (i : ℕ) : 0 < magnitude i := by unfold magnitude; positivity
  have high : t ≤ magnitude ((q+B+C)*N) := by
    rw [Nat.add_mul,Nat.add_mul,magnitude,pow_add,pow_add]
    exact bound.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left height (pos q).le).trans
        (mul_le_mul_of_nonneg_right qn (pos _).le)) (pos _).le)
  refine (mul_le_mul high small nonneg (pos _).le).trans ?_
  rw [magnitude,tolerance_nat,←mul_pow]
  norm_num

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F H : 𝕜 → 𝕜} {z : 𝕜}

theorem chain_slope (n : 0 < N) (height : h ≤ magnitude (B*N))
    (dF : DifferentiableAt 𝕜 F (H z)) (dH : DifferentiableAt 𝕜 H z)
    (bound : ‖deriv F (H z) / F (H z)‖ ≤ magnitude q * h * magnitude (C*N))
    (small : ‖deriv H z‖ ≤ tolerance (((q+B+C)*N:ℕ):ℝ)) :
    ‖deriv (F ∘ H) z / (F ∘ H) z‖ ≤ 1 := by
  rw [deriv_comp z dF dH,Function.comp_apply,mul_div_right_comm,norm_mul]
  exact slope_payment n height bound (norm_nonneg _) small

end CutOverlaps.Geometric

import RestrictionMoments.Equations

/-!
# Collision moments and an exact recursion
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable [Fintype E]

/-- The weight sharing a frequency size with the fixed test point. -/
def bin (x : E → Space J) (w : E → ℝ) (c z : Space J) :=
  ∑ e, if ⟪x e - c, z⟫ = 0 then w e else 0

/-- The sum over all choices of size indices satisfying the equations in U. -/
def trace (x : E → Space J) (w : E → ℝ) (c : Space J) (B : Finset ℝ)
    (U : Submodule ℝ (Space J)) (n : ℕ) :=
  ∑ u : J → B, if sample u ∈ Uᗮ then bin x w c (sample u) ^ n else 0

variable {B : Finset ℝ} {x : E → Space J} {w : E → ℝ}

theorem trace_zero (hB : 0 < B.card) (x : E → Space J) (w : E → ℝ)
    (c : Space J) (U : Submodule ℝ (Space J)) :
    trace x w c B U 0 ≤ (B.card : ℝ) ^ finrank ℝ Uᗮ := by
  simp only [trace, pow_zero, sum_boole]
  exact_mod_cast sample_annihilator hB U

theorem trace_succ (x : E → Space J) (w : E → ℝ) (c : Space J)
    (B : Finset ℝ) (U : Submodule ℝ (Space J)) (n : ℕ) :
    trace x w c B U (n+1) =
      ∑ e, w e * trace x w c B (extend U (x e - c)) n := by
  unfold trace
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset E))]
  refine sum_congr rfl fun u _ => ?_
  by_cases hv : sample u ∈ Uᗮ
  · rw [if_pos hv, pow_succ']
    unfold bin
    rw [sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [extend_mem_iff]
    by_cases he : ⟪x e - c, sample u⟫ = 0 <;> simp [hv, he]
  · simp [extend_mem_iff, hv]

theorem trace_bot (x : E → Space J) (w : E → ℝ) (c : Space J)
    (B : Finset ℝ) (n : ℕ) :
    trace x w c B ⊥ n = ∑ u : J → B, bin x w c (sample u) ^ n := by
  simp [trace]

end
end RestrictionMoments

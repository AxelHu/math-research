import PoissonSeries
import ProjectiveLift

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I) (g : S → I → ℝ)

def drift (s : S) := ∑ i, P.p s i * g s i

def corrected := P.increment g (P.poisson (P.drift g))

def second (s : S) := ∑ i, P.p s i * (P.corrected g s i)^2

theorem mean_zero (h : P.Decays (P.drift g)) (s : S) :
    ∑ i, P.p s i * P.corrected g s i = 0 := by
  have ht := h.equation s
  unfold step drift at ht
  unfold corrected increment drift
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    P.total, one_mul]
  linarith

theorem corrected_bound {G D : ℝ} (b : ∀ s i, |g s i| ≤ G)
    (he : ∀ s, |P.poisson (P.drift g) s| ≤ D) (s : S) (i : I) :
    |P.corrected g s i| ≤ G+D+D := by
  unfold corrected increment
  apply (abs_sub _ _).trans
  exact add_le_add ((abs_add_le _ _).trans (add_le_add (b _ _) (he _))) (he _)

theorem second_clock {a : ℝ} (ha : 0 < a)
    (h : P.Decays (fun s => P.second g s - a)) :
    ∃ (q : S → ℝ) (L : ℝ), (∀ s, |q s| ≤ L) ∧
      ∀ s, P.second g s = a * (1 + q s - P.step q s) := by
  let f := fun s => P.second g s - a
  obtain ⟨D,_,b⟩ := h.bound
  refine ⟨fun s => a⁻¹ * P.poisson f s, a⁻¹ * D, fun s => ?_, fun s => ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
    exact mul_le_mul_of_nonneg_left (b s) (inv_pos.mpr ha).le
  rw [P.step_smul]
  have eq : P.poisson f s = (P.second g s - a) + P.step (P.poisson f) s := h.equation s
  rw [mul_sub, mul_add, mul_one, ← mul_assoc, ← mul_assoc a a⁻¹,
      mul_inv_cancel₀ ha.ne', one_mul, one_mul]
  linarith

end Chain
end FlagRecovery.Barrier

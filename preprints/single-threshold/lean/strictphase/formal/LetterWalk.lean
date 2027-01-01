import SurvivalEstimate

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Row

variable {I : Type*} [Fintype I] {p : I → ℝ}

/-- A homogeneous letter law, used with the true logarithmic Jacobian. -/
def chain (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (δ : I → ℝ) :
    Chain ℝ I where
  move := fun s i => s + δ i
  p := fun _ i => p i
  nonneg := fun _ i => (hp i).le
  total := fun _ => h1

def spread (p δ : I → ℝ) := ∑ i, p i * (δ i)^2

def jump (δ : I → ℝ) := ∑ i, |δ i|

theorem spread_pos (hp : ∀ i, 0 < p i) {δ : I → ℝ} (h : ∃ i, δ i ≠ 0) :
    0 < spread p δ := by
  obtain ⟨j,hj⟩ := h
  apply sum_pos'
  · exact fun i _ => mul_nonneg (hp i).le (sq_nonneg _)
  · exact ⟨j, mem_univ _, mul_pos (hp j) (sq_pos_of_ne_zero hj)⟩

theorem variance (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (δ : I → ℝ)
    (s : ℝ) :
    spread p δ ≤ (chain hp h1 δ).atTime (fun t => (id t - id s)^2) 1 s := by
  simp only [spread, Chain.atTime, Chain.step, chain, id, add_sub_cancel_left, le_refl]

theorem walk (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) {δ : I → ℝ}
    (hc : ∑ i, p i * δ i = 0) :
    Walk (chain hp h1 δ) id id 0 (jump δ) where
  D0 := le_rfl
  J0 := sum_nonneg fun _ _ => abs_nonneg _
  correct := fun s => by simp
  centred := by
    intro s
    simp only [Chain.step, chain, id, mul_add, sum_add_distrib, ← sum_mul, h1, hc,
      one_mul, add_zero]
  jump := by
    intro s i
    simp only [id, chain, add_sub_cancel_left]
    exact single_le_sum (f := fun j => |δ j|) (fun j _ => abs_nonneg _) (mem_univ i)

end Row
end FlagRecovery.Barrier

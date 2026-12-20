import MobiusOverlaps.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Pass from uniform finite inequalities to vanishing normalized
information. The truncation is chosen before passing to large n. -/

noncomputable section
open Filter Topology
namespace MobiusOverlaps.Cuts

def Negligible (a : ℕ → ℝ) := Tendsto (fun n : ℕ => a n / n) atTop (𝓝 0)

theorem comparison_limit {a b d : ℕ → ℝ} {M : ℝ}
    (hm : 0 ≤ M) (size : ∀ᶠ n in atTop, d n ≤ M * n) (pos : ∀ n, 0 ≤ b n)
    (cost : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ n, b n ≤
      (2*C)*a n + 3*(2*C)+3 + (2*η)*d n)
    (ha : Negligible a) : Negligible b := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun n =>
    h.trans_le (div_nonneg (pos n) (by positivity)),fun ε hε => ?_⟩
  let η := ε/(4*(M+1))
  have hη : 0 < η := by unfold η; positivity
  have he : 2*η*M < ε := by
    have z : η * (4*(M+1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨C,hC⟩ := cost _ hη
  unfold Negligible at ha
  have c : Tendsto (fun n : ℕ => (3*(2*C)+3)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := ((ha.const_mul (2*C)).add c).add_const (2*η*M)
  rw [mul_zero,add_zero,zero_add] at t
  filter_upwards [eventually_gt_atTop 0,size,t.eventually (gt_mem_nhds he)] with n hn hsize ht
  have np : 0 < (n:ℝ) := by positivity
  refine lt_of_le_of_lt ?_ ht
  dsimp only
  rw [div_le_iff₀ np]
  refine (hC n).trans ?_
  rw [add_mul,add_mul, mul_assoc (2*C) _ (n:ℝ),div_mul_cancel₀ _ np.ne',
    div_mul_cancel₀ _ np.ne']
  linarith only [mul_le_mul_of_nonneg_left hsize (show 0 ≤ 2*η by positivity)]

end MobiusOverlaps.Cuts

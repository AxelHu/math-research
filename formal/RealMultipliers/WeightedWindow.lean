import RealMultipliers.ForcingWindow
import RealMultipliers.SpeedForcing

/-! A uniform sufficient condition for the lower endpoint. It applies to
every finite family with a local derivative cap, whether or not that cap
is attained. -/

noncomputable section
namespace RealMultipliers
open Blocks
variable {ι : Type*} [Finite ι] [DecidableEq ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {r δ : ℝ}

theorem Family.weighted_window (F : Family Ω φ) (hr : 0 < r) (hs : r < 1)
    (hcap : LocalCap Ω φ r) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k →
      (n:ℝ) ≤ L*k/r^k → Determines Ω φ δ n k := by
  obtain ⟨C,hC,hforce⟩ := F.weighted_forcing hr hs hcap
  have ht := Real.log_pos (show 1 < 1+δ by linarith)
  refine ⟨Real.log (1+δ)/C, by positivity, ?_⟩
  intro n hn k hk hsize
  have ht' : C*((n:ℝ)/k)*r^k ≤ Real.log (1+δ) := by
    field_simp at hsize ⊢
    linarith
  refine ⟨hk, ?_⟩
  intro u v hu hv hc x hx y hy fx fy
  have hu' := List.ne_nil_of_length_pos (show 0 < u.length by rwa [hu])
  have hv' := List.ne_nil_of_length_pos (show 0 < v.length by rwa [hv])
  apply (hforce k hk u v hu' hv' (hu.trans hv.symm) (hc k hk le_rfl) x hx y hy fx fy).trans
  rw [hu, sub_le_iff_le_add, add_comm δ, ← Real.le_log_iff_exp_le (by positivity)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le) (pow_nonneg hr.le _)).trans ht'

end RealMultipliers

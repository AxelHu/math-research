import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Geometric loss at a fixed expansion factor gives a power law at
every radius. The input quantity need not be monotone. -/
noncomputable section
namespace ConditionalPowers.PinSlab
open Real Filter Topology

theorem power_rate {J : Type*} (f : J → ℝ → ℝ) (ht : ∀ j r, f j r ≤ 1)
    {δ ρ ε : ℝ} (hd : 0 < δ) (hr : 0 < ρ) (hr' : ρ < 1)
    (he : 0 < ε) (he' : ε < 1)
    (step : ∀ r : ℝ, 0 < r → r ≤ δ → ∀ B : ℝ, 0 ≤ B →
      (∀ j, f j (r/ρ) ≤ B) → ∀ j, f j r ≤ (1-ε)*B) :
    ∃ S α : ℝ, 0 < S ∧ 0 < α ∧ ∀ j r, 0 < r → f j r ≤ S*r^α := by
  let α := log (1-ε)/log ρ
  have ha : 0 < α :=
    div_pos_of_neg_of_neg (log_neg (by linarith) (by linarith)) (log_neg hr hr')
  have hscale : ρ^α = 1-ε := by
    rw [rpow_def_of_pos hr]
    unfold α
    rw [mul_div_cancel₀ _ (log_neg hr hr').ne, exp_log (by linarith)]
  let S := (δ^α)⁻¹
  have hs : 0 < S := by unfold S; positivity
  have big (r : ℝ) (h : δ ≤ r) (j : J) : f j r ≤ S*r^α := by
    apply (ht j r).trans
    have hle := rpow_le_rpow hd.le h ha.le
    exact (inv_mul_cancel₀ (by positivity : δ^α ≠ 0)).symm.le.trans
      (mul_le_mul_of_nonneg_left hle hs.le)
  have levels (n : ℕ) : ∀ r : ℝ, 0 < r → δ*ρ^n ≤ r → ∀ j, f j r ≤ S*r^α := by
    induction n with
    | zero =>
      intro r _ h
      exact big r (by simpa using h)
    | succ n ih =>
      intro r hp h j
      by_cases hb : δ ≤ r
      · exact big r hb j
      have hn : δ*ρ^n ≤ r/ρ := (le_div_iff₀ hr).mpr (by rwa [mul_assoc, ← pow_succ])
      have hu := step r hp (le_of_not_ge hb) (S*(r/ρ)^α) (by positivity)
        (ih (r/ρ) (by positivity) hn) j
      apply hu.trans_eq
      rw [← hscale, Real.div_rpow hp.le hr.le]
      field_simp
  refine ⟨S,α,hs,ha,?_⟩
  intro j r hp
  have ht0 : Tendsto (fun n : ℕ => δ*ρ^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul δ
  obtain ⟨n,hn⟩ := (ht0.eventually (gt_mem_nhds hp)).exists
  exact levels n r hp (le_of_lt hn) j

end ConditionalPowers.PinSlab

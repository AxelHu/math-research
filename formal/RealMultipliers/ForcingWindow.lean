import RealMultipliers.Forcing

/-! Positive window lengths which determine all length-n multipliers to
within a prescribed relative error. A uniform sufficient condition. -/

noncomputable section
namespace RealMultipliers
open Blocks

variable {ι : Type*} [DecidableEq ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ}
    {δ α : ℝ} {n k j : ℕ}

def Determines (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (δ : ℝ) (n k : ℕ) : Prop :=
  0 < k ∧ ∀ u v : List ι, u.length = n → v.length = n →
    (∀ j : ℕ, 0 < j → j ≤ k → ∀ b, (cyclic j u).count b = (cyclic j v).count b) →
    ∀ x ∈ Ω, ∀ y ∈ Ω, word φ u x = x → word φ v y = y →
      ‖deriv (word φ u) x / deriv (word φ v) y - 1‖ ≤ δ

theorem Determines.mono (h : Determines Ω φ δ n j) (hjk : j ≤ k) :
    Determines Ω φ δ n k :=
  ⟨h.1.trans_le hjk, fun u v hu hv hc =>
    h.2 u v hu hv (fun m hm hm' => hc m hm (hm'.trans hjk))⟩

theorem Family.upper_window [Finite ι] (F : Family Ω φ) (hα : Critical Ω φ α)
    (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k →
      Real.log n / α + B ≤ k → Determines Ω φ δ n k := by
  obtain ⟨C,hC,he⟩ := F.forcing hα
  let t := Real.log (1+δ)
  have ht : 0 < t := Real.log_pos (by linarith)
  have ha := hα.1
  refine ⟨|Real.log C - Real.log t| / α, by positivity, ?_⟩
  intro n hn k hk hg
  have hn' : (0:ℝ) < n := by positivity
  have hsize : C*n*Real.exp (-α*k) ≤ t := by
    have hlog : Real.log (C*n*Real.exp (-α*k)) ≤ Real.log t := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul hC.ne' hn'.ne', Real.log_exp]
      rw [← add_div, div_le_iff₀ ha] at hg
      linarith [le_abs_self (Real.log C - Real.log t)]
    have hx := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by positivity), Real.exp_log ht] at hx
  refine ⟨hk, ?_⟩
  intro u v hu hv hc x hx y hy fx fy
  have hu' := List.ne_nil_of_length_pos (show 0 < u.length by rwa [hu])
  have hv' := List.ne_nil_of_length_pos (show 0 < v.length by rwa [hv])
  apply (he k hk u v hu' hv' (hu.trans hv.symm) (hc k hk le_rfl) x hx y hy fx fy).trans
  have hm : ((min u.length (k*changes u v) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (min_le_left _ _).trans_eq hu
  have he' := Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC.le)
      (Real.exp_pos _).le).trans hsize)
  unfold t at he'
  rw [Real.exp_log (by positivity)] at he'
  linarith

end RealMultipliers

import PinnedProfiles.Moving

/-! A root contribution at a scalar evaluation and the finite weighted sum over roots. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


open Real

theorem root_sqrt {Δ : ℝ} {n : ℕ} (hs : 2 ≤ scale n)
    (he : Δ ≤ exp (-((n:ℝ) ^ (2/3:ℝ)))) : √Δ ≤ exp (-√(n:ℝ)) := by
  have h₀ : 0 ≤ scale n := by linarith
  have h₁ : √(n:ℝ) = (scale n)^6 := by
    rw [sqrt_eq_rpow, scale, ← rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have h₂ : 2 ≤ scale n ^ 2 := by nlinarith
  apply sqrt_le_iff.mpr
  refine ⟨(exp_pos _).le,he.trans ?_⟩
  rw [sq,← exp_add,exp_le_exp,h₁,← scale_eight]
  linarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg h₀ 6)]

variable {Ω I Γ H K : Type*} [Fintype Ω] [Fintype I] [Fintype Γ] [Fintype H] [Fintype K]
  {J n D₀ c m : ℕ} (T : Tilt Ω I J) (R : Γ → ReverseTree Ω H K J (width c m))

theorem observed {P : ℕ} {d κ v s δ ζ C : ℝ} {noise : Ω → Prop}
    (U : Block n D₀ c m J ζ d κ P) (G : Gaps d v s δ ζ c)
    (hk : 0 ≤ κ) (hc : 0 ≤ C) (hp : (gridCost Γ:ℝ)+9+C ≤ P)
    (F : BandInput T R noise n D₀ d κ v s δ ζ C P)
    {M : ℝ} (hm : 0 ≤ M) (Y : Ω → ℝ) (hy : ∀ x, T.E x → (Y x)^2 ≤ M^2 * T.A 0 x) :
    T.μ.ev (fun x => if T.E x then |Y x| else 0) ≤ M * exp (-√(n:ℝ)) := by
  have hs : 2 ≤ scale n := by
    linarith only [G.dim,U.space,U.scaleOne,
      mul_le_mul_of_nonneg_right G.tiny (zero_le_one.trans U.scaleOne)]
  exact (T.evaluated hm Y hy).trans (mul_le_mul_of_nonneg_left
    (root_sqrt hs (moving_energy T R U G hk hc hp F).le) hm)

theorem sum_roots {D : Type*} (S : Finset D) (w Y : D → ℝ) {M : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hy : ∀ i ∈ S, Y i ≤ M * exp (-√(n:ℝ))) :
    (∑ i ∈ S, w i * Y i) ≤ M * exp (-√(n:ℝ)) * ∑ i ∈ S, w i := by
  rw [mul_comm, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy i hi) (hw i hi)

end PinnedProfiles

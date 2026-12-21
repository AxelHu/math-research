import PairedEntropy.Sandwich

/-! A two-tree entropy gap forces either a small density transfer term or large forward entropy cost. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] [Fintype I] [Fintype K] {J l m : ℕ}
  (T : Tilt Ω I J) (A : Plan l m J) (Y : ℕ → ℕ → Ω → K)

variable {d b ε p C B X Z r t eX eY eW : ℝ}

variable {F G : Type*} [Fintype F] [Fintype G]

/-- The angular prior may change completely from one block to the next.
All probability tails refer to the original law. -/
structure Data (source : Ω → F) (angle : ℕ → Ω → G) (noise : Ω → Prop)
    (d b ε p C B X Z r t eX eY eW : ℝ) : Prop where
  dim : 0 ≤ d
  scale : 0 ≤ b
  slack : 0 ≤ C
  tolerance : 0 < ε
  weight : 0 < p
  rare : exp (d*b)*p ≤ exp (-(2*b))
  bound : 0 < B
  energy : ∀ x, T.A J x ≤ B
  tail : T.μ.mass noise ≤ eW
  fanout : Fanout T.cell J (exp (d*b))
  direction : Angular Y l m (d*b)
  spatial : Terminal T.μ T.E source T.cell J r X eX
  ends : ∀ i < l, Terminal T.μ T.E (angle i) (Y i) m t Z eY
  reciprocal : ∀ h : 0 < T.delta, Polar T A Y h noise ε p C

theorem spend (h : 0 < T.delta) (l : ℕ) (hd : 0 ≤ d)
    (hA : ∀ x, T.A J x ≤ B) (he : 0 < ε) :
    (1+(l:ℝ)+d)*(T.law h).kl T.μ +
      3*(d*b)*(∑ i ∈ range J, (T.law h).mass (T.unstable ε i)) ≤
        price l d b ε * log (B/T.delta) := by
  have h₁ : 1+(l:ℝ)+d ≤ price l d b ε := le_max_left _ _
  have h₂ : 3*(d*b) ≤ price l d b ε * log (1+ε) :=
    (div_le_iff₀ (log_pos (by linarith))).mp (le_max_right _ _)
  have h₃ := sum_nonneg (s:=range J) fun i _ => (T.law h).mass_nonneg (T.unstable ε i)
  have h₄ := (T.law h).kl_nonneg _ (T.ac h)
  linarith only [mul_le_mul_of_nonneg_right h₁ h₄, mul_le_mul_of_nonneg_right h₂ h₃,
    mul_le_mul_of_nonneg_left (T.budget h hA he) (price_pos l b ε hd).le]

variable {source : Ω → F} {angle : ℕ → Ω → G} {noise : Ω → Prop}

theorem balance (h : 0 < T.delta)
    (D : Data T A Y source angle noise d b ε p C B X Z r t eX eY eW) :
    defect l m J X Z r t C d b ≤ price l d b ε * log (B/T.delta) +
      (B/T.delta)*errors l J X Z eX eY eW p d b := by
  have hl := paired_lower T A Y h source angle D.dim D.scale D.bound D.energy D.fanout
    D.direction D.spatial D.ends
  have hu := paired_upper T A Y h noise D.dim D.scale D.slack D.weight D.rare D.bound
    D.energy D.tail D.fanout D.direction (D.reciprocal h)
  have hs := spend T (b:=b) h l D.dim D.energy D.tolerance
  unfold defect errors
  linarith only [hl,hu,hs]

end PairedEntropy

import PairedEntropy.Budget

/-! A sharp-order frequency bound from the finite spatial and reverse angular trees. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


def rate (l : ℕ) (d b ε η a : ℝ) :=
  min (η/(2*price l d b ε)) (a/(2*((l:ℝ)+4)))

theorem rate_pos (l : ℕ) (b ε : ℝ) {d η a : ℝ}
    (hd : 0 ≤ d) (he : 0 < η) (ha : 0 < a) : 0 < rate l d b ε η a := by
  have := price_pos l b ε hd
  unfold rate
  positivity

/-- The three exceptional probabilities are on the original law. A common
rate on the shorter angular width suffices, with arbitrary fixed prefactor. -/
structure Tails (m : ℕ) (b d n X Z eX eY eW a M : ℝ) : Prop where
  decay : 0 < a
  constant : 0 ≤ M
  x_lower : 0 ≤ X
  z_lower : 0 ≤ Z
  x_upper : X ≤ d*n
  z_upper : Z ≤ d*(m*b)
  spatial : eX ≤ M*exp (-a*(m*b))
  angular : eY ≤ M*exp (-a*(m*b))
  noise : eW ≤ M*exp (-a*(m*b))

variable {Ω I Y₀ F G : Type*} [Fintype Ω] [Fintype I] [Fintype Y₀] [Fintype F] [Fintype G]
  {l m : ℕ} {n d b ε p C B X Z r t eX eY eW s q η K : ℝ}
  (T : Tilt Ω I (duration l m)) (Y : ℕ → ℕ → Ω → Y₀)
  {source : Ω → F} {angle : ℕ → Ω → G} {noise : Ω → Prop}
  (D : Data T (Plan.reversed l m) Y source angle noise d b ε p C B X Z r t eX eY eW)
  (U : Budget l m n b d s q η K C X Z r t)
  {a M : ℝ} (E : Tails m b d n X Z eX eY eW a M)

include D U E

theorem band_energy :
    T.delta ≤ B*(1+2*prefactor d M p/η)*exp (-(rate l d b ε η a)*n) := by
  have hh := width_tail E.decay.le (by positivity) (U.clock.twice U.buffer) E.constant
  have he := error_bound (Plan.reversed l m) U.dim U.clock.step.le E.constant D.weight
    U.clock.length E.x_lower E.x_upper E.z_lower E.z_upper
    (E.spatial.trans hh) (E.angular.trans hh) (E.noise.trans hh)
  have hf : 0 ≤ prefactor d M p := by
    have := D.dim
    have := D.weight
    have := E.constant
    unfold prefactor
    positivity
  exact exp_energy T (Plan.reversed l m) Y D U.positive U.eta (price_pos l b ε U.dim)
    hf le_rfl U.gain he

theorem band_observation {A : ℝ} (hA : 0 ≤ A) (f : Ω → ℝ)
    (hf : ∀ x, T.E x → (f x)^2 ≤ A^2*T.A 0 x) :
    T.μ.ev (fun x => if T.E x then |f x| else 0) ≤
      A * √(B*(1+2*prefactor d M p/η))*exp (-(rate l d b ε η a/2)*n) := by
  have hc : 0 ≤ B*(1+2*prefactor d M p/η) := by
    have := D.dim
    have := D.weight
    have := D.bound
    have := E.constant
    have := U.eta
    unfold prefactor
    positivity
  refine (T.evaluated hA f hf).trans
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (band_energy T Y D U E)) hA).trans_eq ?_)
  rw [sqrt_mul hc, show exp (-(rate l d b ε η a)*n) =
      exp (-(rate l d b ε η a/2)*n)^2 by rw [sq,←exp_add];congr 1;ring,
      sqrt_sq_eq_abs, abs_of_pos (exp_pos _),mul_assoc]

end PairedEntropy

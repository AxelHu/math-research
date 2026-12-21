import CutOverlaps.RatioSmall

/-! A sparse resolution at a positive entropy level can
only exist below the entropy rate of the linear factors.
The input requires arbitrarily long samples along each
fixed progression. -/

noncomputable section
open Filter MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine
open Lags

universe w

variable {A E G L : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [AddCommMonoid E] [PseudoMetricSpace E] [Fintype G]
    {p : Process A} {g : Gauge E} {τ : A → ℝ} {f : A → AddMonoid.End E}
    {c : A → E} {γ : ℝ}

def Frequent (p : Process A) (g : Gauge E) (f : A → AddMonoid.End E)
    (c : A → E) (τ : A → ℝ) (γ : ℝ) :=
  ∀ b : ℕ, 0 < b → ∀ η : ℝ, 0 < η → ∀ k : ℕ, ∃ t : ℕ, k ≤ t ∧
    ∃ m : ℕ, 0 < m ∧ ∃ pn : 0 < t*b, ∃ X : Type w, ∃ space : MeasurableSpace X,
    letI := space
    ∃ e : Experiment p (Draws.Space (t*b) m) X,
    ∃ d : Query e g f c τ b t (Draws.plan pn m),
      (Draws.plan pn m).cost e ≤ η*((8*(t*b)*m:ℕ):ℝ) ∧
      d.lost ≤ η*((m:ℝ)*((t*b:ℕ):ℝ)) ∧ γ*((m:ℝ)*((t*b:ℕ):ℝ)) ≤ d.reward

theorem upper (a : Grids g G L) (hp : p.Positive) (speed : ∀ a, 0 < τ a)
    (experiments : Frequent p g f c τ γ) : γ ≤ rateOf f p := by
  by_contra! gt
  obtain ⟨b,pb,η,pos,h⟩ := normalized a hp speed f c (half_pos (sub_pos.mpr gt))
  obtain ⟨k,large⟩ := eventually_atTop.1 h
  obtain ⟨t,high,m,pm,pn,X,space,e,d,few,low,earn⟩ :=
    experiments b pb η pos k
  have le := earn.trans (large t high m pn e d few low)
  have unit := le_of_mul_le_mul_right le (by positivity : 0 < (m:ℝ)*((t*b:ℕ):ℝ))
  linarith only [unit,gt]

end CutOverlaps.Dictionary.Affine

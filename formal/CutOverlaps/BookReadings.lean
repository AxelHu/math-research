import CutOverlaps.BookWords

/-! Entropy and dispersion at all tested positions of a
schedule. The conditioning data can be arbitrary. Only
the resulting support and integrability matter here. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary
open Lags

variable {A E I Ω X : Type*} [MeasurableSpace A] [AddCommMonoid E]
    [Fintype I] [Fintype Ω] [MeasurableSpace X] {p : Process A}
    {N n m : ℕ} {τ : A → ℝ} {g : Gauge E} {v : Word A n → I → E}
    (q : Schedule Ω N n m) (e : Experiment p Ω X)

def income (d : Ω → X → ℕ → Law E) (u : Ω) (z : X) :=
  ∑ i ∈ q.starts u, (d u z i).information

def escape (g : Gauge E) (τ : A → ℝ) (d : Ω → X → ℕ → Law E) (u : Ω) (z : X) :=
  ∑ i ∈ q.starts u,
    g.tail (d u z i) (translated (e.levels u z) (tick τ (e.path u z) i))

structure Test (g : Gauge E) (v : Word A n → I → E) (τ : A → ℝ) where
  draw : Ω → X → ℕ → Law E
  valid : ∀ u, ∀ᵐ z ∂e.law u, ∀ i ∈ q.starts u, g.valid (draw u z i) ∧
    Fits (v (block i n (e.path u z))) (draw u z i)
  receive : ∀ u, Integrable (income q draw u) (e.law u)
  spend : ∀ u, Integrable (escape q e g τ draw u) (e.law u)

variable {q e} (d : Test q e g v τ)

def Test.reward := ∑ u, q.prob u * ∫ z, income q d.draw u z ∂e.law u

def Test.lost := ∑ u, q.prob u * ∫ z, escape q e g τ d.draw u z ∂e.law u

end CutOverlaps.Dictionary

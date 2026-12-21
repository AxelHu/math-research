import CutOverlaps.BookSupport

/-! At the sampled word the ordered factors are known.
This is the only algebraic support requirement on the
conditional law supplied by sparse resolution. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine
open Lags

variable {A E X : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [AddCommMonoid E] [MeasurableSpace X] {p : Process A} {b t m : ℕ}

structure Observation (g : Gauge E) (f : A → AddMonoid.End E) (c : A → E)
    (τ : A → ℝ) (b t m : ℕ) (pn : 0 < t*b)
    (e : Experiment p (Draws.Space (t*b) m) X) where
  draw : Draws.Space (t*b) m → X → ℕ → Law E
  valid : ∀ u, ∀ᵐ z ∂e.law u, ∀ i ∈ Draws.samples u, g.valid (draw u z i) ∧
    Supported f c b t (block i (t*b) (e.path u z)) (draw u z i)
  receive : ∀ u, Integrable (income (Draws.plan pn m) draw u) (e.law u)
  spend : ∀ u, Integrable (escape (Draws.plan pn m) e g τ draw u) (e.law u)

variable {g : Gauge E} {f : A → AddMonoid.End E} {c : A → E} {τ : A → ℝ}
    {pn : 0 < t*b} {e : Experiment p (Draws.Space (t*b) m) X}

def Observation.test (d : Observation g f c τ b t m pn e) :
    Test (Draws.plan pn m) e g (vectors f c b t) τ where
  draw := d.draw
  valid u := by
    filter_upwards [d.valid u] with z hz
    intro i hi
    exact ⟨(hz i hi).1,fit f c (hz i hi).2⟩
  receive := d.receive
  spend := d.spend

end CutOverlaps.Dictionary.Affine

import CutOverlaps.FactorRows

/-! The input posterior can use arbitrary information
which determines the translated mask. It need not read
any of the block factors. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine
open Lags

variable {A E Ω X : Type*} [MeasurableSpace A] [Nonempty A] [Fintype Ω]
    [MeasurableSpace X] [AddCommMonoid E] {p : Process A}
    {N n m b t : ℕ} (e : Experiment p Ω X)

def seen (n : ℕ) (v : Ω) (i : ℕ) (z : X) := block i n (e.path v z)

def level (τ : A → ℝ) (v : Ω) (i : ℕ) (z : X) :=
  translated (e.levels v z) (tick τ (e.path v z) i)

def images (f : A → AddMonoid.End E) (c : A → E) (b t : ℕ)
    (source : Ω → X → ℕ → Law (Word A (t*b))) (v : Ω) (z : X) (i : ℕ) :=
  projected f c b t (source v z i)

structure Query (g : Gauge E) (f : A → AddMonoid.End E) (c : A → E)
    (τ : A → ℝ) (b t : ℕ) (q : Schedule Ω N (t*b) m) where
  source : Ω → X → ℕ → Law (Word A (t*b))
  conditional : ∀ v, ∀ i ∈ q.starts v,
    Posterior (e.law v) (seen e (t*b) v i) (level e τ v i) (fun z => source v z i)
  valid : ∀ v, ∀ᵐ z ∂e.law v, ∀ i ∈ q.starts v,
    g.valid (images f c b t source v z i)
  receive : ∀ v, Integrable (income q (images f c b t source) v) (e.law v)
  spend : ∀ v, Integrable (escape q e g τ (images f c b t source) v) (e.law v)

variable {g : Gauge E} {f : A → AddMonoid.End E} {c : A → E} {τ : A → ℝ}
    {q : Schedule Ω N (t*b) m} {e} (d : Query e g f c τ b t q)

def Query.draw := images f c b t d.source

def Query.reward := ∑ v, q.prob v * ∫ z, income q d.draw v z ∂e.law v

def Query.lost := ∑ v, q.prob v * ∫ z, escape q e g τ d.draw v z ∂e.law v

end CutOverlaps.Dictionary.Affine

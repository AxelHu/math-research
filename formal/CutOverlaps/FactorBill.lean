import CutOverlaps.FactorShift

/-! The posterior bill integrates to the entropy of
the ordered list, even when the posterior contains
additional information. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine.Query
open Lags

variable {A E Ω X : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [Fintype Ω] [MeasurableSpace X] [AddCommMonoid E]
    {p : Process A} {e : Experiment p Ω X} {g : Gauge E}
    {f : A → AddMonoid.End E} {c : A → E} {τ : A → ℝ} {N m b t : ℕ}
    {q : Schedule Ω N (t*b) m} (d : Query e g f c τ b t q)

def quote (v : Ω) (z : X) := ∑ i ∈ q.starts v, (d.source v z i).mean (bill p f b t)

theorem quoted (v : Ω) : Integrable (d.quote v) (e.law v) ∧
    (∫ z, d.quote v z ∂e.law v) = (m:ℝ)*entropyOf p (record f b t) := by
  letI := e.prob v
  have test (i) (hi : i ∈ q.starts v) :=
    (d.conditional v i hi).test (seen_measurable e (t*b) v i)
      (fun w _ => bill p f b t w) (fun w => ⟨_,fun _ => le_refl _⟩)
  have ok (i) (hi : i ∈ q.starts v) :
      Integrable (fun z => (d.source v z i).mean (bill p f b t)) (e.law v) := (test i hi).1
  refine ⟨integrable_finset_sum _ ok,?_⟩
  unfold quote
  rw [integral_finset_sum _ ok]
  refine Eq.trans (b := ∑ _ ∈ q.starts v, entropyOf p (record f b t)) ?_ ?_
  · exact sum_congr rfl fun i hi => (test i hi).2.2.trans (at_bill e f b t v i)
  rw [sum_const,q.size,nsmul_eq_mul]

end CutOverlaps.Dictionary.Affine.Query

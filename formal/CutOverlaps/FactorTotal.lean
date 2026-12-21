import CutOverlaps.FactorBudget

/-! Sum the conditional bounds over all offsets. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine
open Lags

theorem budget {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (nn : ∀ v, 0 ≤ P v)
    (one : ∑ v, P v = 1) {a y z : Ω → ℝ} {B T C : ℝ}
    (h : ∀ v, a v ≤ B + (T + C*(2*y v + z v))) :
    ∑ v, P v * a v ≤ B + (T + C*(2*(∑ v, P v*y v) + ∑ v, P v*z v)) := by
  have each (v) : P v*a v ≤ P v*(B+T) + C*(2*(P v*y v) + P v*z v) :=
    (mul_le_mul_of_nonneg_left (h v) (nn v)).trans_eq (by ring)
  refine (sum_le_sum fun v _ => each v).trans_eq ?_
  rw [sum_add_distrib,←sum_mul,one,one_mul,←mul_sum,sum_add_distrib,←mul_sum,add_assoc]

namespace Query

variable {A E G L Ω X : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [Fintype Ω] [MeasurableSpace X] [AddCommMonoid E]
    [PseudoMetricSpace E] [Fintype G] {p : Process A} {e : Experiment p Ω X}
    {g : Gauge E} {f : A → AddMonoid.End E} {c : A → E} {τ : A → ℝ}
    {N m b t : ℕ} {q : Schedule Ω N (t*b) m} (d : Query e g f c τ b t q)
    {ε C : ℝ} (u : Panel g (dictionary f c b t) (t*b) ε C)

theorem total (a : Grids g G L) (hp : p.Positive) (pos : 0 ≤ C) :
    d.reward ≤ (m:ℝ)*(t*entropyOf p (productLabel f b)) +
      ((m:ℝ)*(ε*((t*b:ℕ):ℝ)) + C*(2*d.lost + q.score e τ (rows u))) := by
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (record_cost p f b t) (Nat.cast_nonneg m)) le_rfl)
  exact budget q.prob q.nn q.total (a := fun v => ∫ z, income q d.draw v z ∂e.law v)
    (y := fun v => ∫ z, escape q e g τ d.draw v z ∂e.law v)
    (z := fun v => e.value (rows u) τ v (q.starts v)) (d.given u a hp pos)

end Query
end CutOverlaps.Dictionary.Affine

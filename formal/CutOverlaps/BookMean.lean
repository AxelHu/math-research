import CutOverlaps.BookReadings

/-! Average the deterministic estimate first conditionally
on the offsets, then over the offsets. -/

noncomputable section
open MeasureTheory Finset MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Test
open Lags

variable {A E I Ω X : Type*} [MeasurableSpace A] [AddCommMonoid E]
    [MeasurableSingletonClass A] [Finite A] [Fintype Ω] [MeasurableSpace X]
    {p : Process A} {N n m : ℕ} {τ : A → ℝ} {g : Gauge E} {v : Word A n → I → E}
    {q : Schedule Ω N n m} {e : Experiment p Ω X} {b : Profile A n}
    {ε C : ℝ} (d : Test q e g v τ)

theorem given (h : Controls g v b ε C) (u : Ω) :
    (∫ z, income q d.draw u z ∂e.law u) ≤ (m:ℝ)*(ε*n) +
      C*((∫ z, escape q e g τ d.draw u z ∂e.law u) + e.value b τ u (q.starts u)) := by
  letI := e.prob u
  let Y (z) := score (b.row τ (e.path u z)) (q.starts u) (e.levels u z)
  have yi : Integrable Y (e.law u) := e.integrable_score b τ u (q.starts u)
  have both : Integrable (fun z => escape q e g τ d.draw u z + Y z) (e.law u) :=
    (d.spend u).add yi
  have high := (integrable_const ((m:ℝ)*(ε*n)) (μ := e.law u)).add (both.const_mul C)
  refine le_trans (integral_mono_ae (d.receive u) high ?_) ?_
  · filter_upwards [d.valid u] with z ok
    have le := h.pathwise (e.path u z) τ (q.starts u) (e.levels u z) (d.draw u z) ok
    rw [q.size] at le
    exact le
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (both.const_mul C),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_add (d.spend u) yi]
  exact le_rfl

theorem average (h : Controls g v b ε C) :
    d.reward ≤ (m:ℝ)*(ε*n) + C*(d.lost + q.score e τ b) := by
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (d.given h u) (q.nn u)).trans_eq ?_
  simp_rw [mul_add (q.prob _),mul_left_comm (q.prob _) C]
  rw [sum_add_distrib,←sum_mul,q.total,one_mul,←mul_sum]
  simp_rw [mul_add (q.prob _)]
  rw [sum_add_distrib]
  rfl

end CutOverlaps.Dictionary.Test

import CutOverlaps.LagExperiment

/-! Uniform quantitative delay estimate. The same D is
valid at all lengths and for all choices of the profile,
the sampling rule and the exceptional sets. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Finset
namespace CutOverlaps.Lags

universe u v

variable {A Ω X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [Fintype Ω] [MeasurableSpace X] {N n m K : ℕ} {p : Process A}
    (q : Schedule Ω N n m) (e : Experiment p Ω X)

def Schedule.cost := ∑ u, q.prob u * e.amount u

def Schedule.score (τ : A → ℝ) (b : Profile A n) :=
  ∑ u, q.prob u * e.value b τ u (q.starts u)

theorem Schedule.upper (τ : A → ℝ) (b : Profile A n) {L : ℝ} (pos : 0 < L) :
    q.score e τ b ≤ q.cost e * L +
      ∑ u, q.prob u * ∫ x, b.charge τ (q.starts u) L x ∂p.law := by
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (e.bound b τ u (q.starts u) pos) (q.nn u)).trans_eq ?_
  simp_rw [mul_add]
  rw [sum_add_distrib,Schedule.cost,sum_mul]
  simp_rw [mul_assoc]

theorem estimate (p : Process A) {η : ℝ} (small : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {Ω : Type u} {X : Type v} [Fintype Ω] [MeasurableSpace X],
      ∀ {N n m K : ℕ}, 0 < n → ∀ b : Profile A n,
      ∀ {τ : A → ℝ}, Pace τ K → ∀ q : Schedule Ω N n m,
      ∀ e : Experiment p Ω X, ∀ L : ℝ, 0 < L →
      q.score e τ b ≤ q.cost e * L +
        (D/L * ((m:ℝ)*n + N*((K:ℝ)+1)) + (m:ℝ)*(η*n)) := by
  obtain ⟨D,high,base⟩ := all_starts p small
  refine ⟨D,high,?_⟩
  intro Ω X inst space N n m K pn b τ pace q e L pos
  exact (q.upper e τ b pos).trans (add_le_add le_rfl
    (b.mean_charge p q pn pace pos (zero_le_one.trans high)
      (fun S => base n pn b τ S L pos)))

end CutOverlaps.Lags

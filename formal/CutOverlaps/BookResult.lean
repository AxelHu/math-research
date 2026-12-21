import CutOverlaps.BookObservation

/-! With the actual affine block code and the independent
offsets of the sampling experiment, sparse dispersion
excludes a positive conditional entropy rate. -/

noncomputable section
open MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine
open Lags

universe w

variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype A] [AddCommMonoid E]
    {τ : A → ℝ} {ε : ℝ}

theorem sparse_entropy (p : Process A) (g : Gauge E) (speed : ∀ a, 0 < τ a)
    (f : A → AddMonoid.End E) (c : A → E) {b : ℕ} (pb : 0 < b) (fee : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ t : ℕ in atTop, ∀ {X : Type w} [MeasurableSpace X]
      (m : ℕ) (pn : 0 < t*b) (e : Experiment p (Draws.Space (t*b) m) X),
      ∀ d : Observation g f c τ b t m pn e,
      (Draws.plan pn m).cost e ≤ η*((8*(t*b)*m:ℕ):ℝ) →
      d.test.lost ≤ η*((m:ℝ)*((t*b:ℕ):ℝ)) →
      d.test.reward ≤ ε*((m:ℝ)*((t*b:ℕ):ℝ)) := by
  have big : 1 ≤ (Fintype.card A:ℝ)^b :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos))
  obtain ⟨η,pos,h⟩ := rare p g speed big fee
  obtain ⟨k,threshold⟩ := eventually_atTop.1 h
  refine ⟨η,pos,?_⟩
  filter_upwards [eventually_ge_atTop k] with t large
  intro X inst m pn e d few low
  have le : k ≤ t*b := large.trans (Nat.le_mul_of_pos_right t pb)
  have count : ((8*(t*b)*m:ℕ):ℝ) ≤ 8*((m:ℝ)*((t*b:ℕ):ℝ)) := by
    push_cast
    exact le_of_eq (by ring)
  exact threshold (t*b) le (size A b t pb) count d.test few low

end CutOverlaps.Dictionary.Affine

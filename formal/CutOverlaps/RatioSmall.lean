import CutOverlaps.RatioRate

/-! Choose a single block length before the delay
and tail tolerances. A positive entropy rate can be
retained as an explicit error term. -/

noncomputable section
open Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine
open Lags

universe w

variable {A E G L : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [AddCommMonoid E] [PseudoMetricSpace E] [Fintype G]
    {p : Process A} {g : Gauge E} {τ : A → ℝ} {ε : ℝ}

omit [PseudoMetricSpace E] in
theorem entropy_nonnegative (p : Process A) (f : A → AddMonoid.End E) :
    0 ≤ rateOf f p := by
  refine ge_of_tendsto (rate_limit f p) (Eventually.of_forall ?_)
  intro n
  exact div_nonneg (Cells.entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _)

omit [PseudoMetricSpace E] in
theorem choose_block (p : Process A) (f : A → AddMonoid.End E) (fee : 0 < ε) :
    ∃ b : ℕ, 0 < b ∧ entropyOf p (productLabel f b) ≤ (rateOf f p + ε)*b := by
  have high := (rate_limit f p).eventually
    (gt_mem_nhds (show rateOf f p < rateOf f p + ε by linarith))
  obtain ⟨b,pos,h⟩ := ((eventually_gt_atTop 0).and high).exists
  exact ⟨b,pos,(div_le_iff₀ (Nat.cast_pos.mpr pos)).mp (le_of_lt h)⟩

theorem normalized (a : Grids g G L) (hp : p.Positive) (speed : ∀ a, 0 < τ a)
    (f : A → AddMonoid.End E) (c : A → E) (fee : 0 < ε) :
    ∃ b : ℕ, 0 < b ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ t : ℕ in atTop,
      ∀ {X : Type w} [MeasurableSpace X] (m : ℕ) (pn : 0 < t*b)
        (e : Experiment p (Draws.Space (t*b) m) X)
        (d : Query e g f c τ b t (Draws.plan pn m)),
      (Draws.plan pn m).cost e ≤ η*((8*(t*b)*m:ℕ):ℝ) →
      d.lost ≤ η*((m:ℝ)*((t*b:ℕ):ℝ)) →
      d.reward ≤ (rateOf f p + ε)*((m:ℝ)*((t*b:ℕ):ℝ)) := by
  obtain ⟨b,pb,hb⟩ := choose_block p f (half_pos fee)
  obtain ⟨η,hη,h⟩ := posterior_bound a hp speed f c pb (half_pos fee)
  refine ⟨b,pb,η,hη,?_⟩
  filter_upwards [h] with t high
  intro X space m pn e d few low
  have count : ((8*(t*b)*m:ℕ):ℝ) ≤ 8*((m:ℝ)*((t*b:ℕ):ℝ)) := by
    push_cast
    exact le_of_eq (by ring)
  refine (high count d few low).trans ?_
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (m:ℝ)*t)]

end CutOverlaps.Dictionary.Affine

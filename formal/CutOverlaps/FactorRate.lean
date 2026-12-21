import CutOverlaps.FactorTotal

/-! Entropy is bounded directly on the original
posterior translations. The only cost of the ordered
factors is their stationary one-block entropy. -/

noncomputable section
open Filter MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine
open Lags

universe u v

variable {A E G L : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [AddCommMonoid E] [PseudoMetricSpace E] [Fintype G]
    {p : Process A} {g : Gauge E} {τ : A → ℝ} {b : ℕ} {ε : ℝ}

theorem posterior_bound (a : Grids g G L) (hp : p.Positive) (speed : ∀ a, 0 < τ a)
    (f : A → AddMonoid.End E) (c : A → E) (pb : 0 < b) (fee : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ t : ℕ in atTop, ∀ {Ω : Type u} {X : Type v}
      [Fintype Ω] [MeasurableSpace X] {N m : ℕ},
      (N:ℝ) ≤ 8*((m:ℝ)*((t*b:ℕ):ℝ)) →
      ∀ {q : Schedule Ω N (t*b) m} {e : Experiment p Ω X} (d : Query e g f c τ b t q),
      q.cost e ≤ η*N → d.lost ≤ η*((m:ℝ)*((t*b:ℕ):ℝ)) →
      d.reward ≤ (m:ℝ)*(t*entropyOf p (productLabel f b)) +
        ε*((m:ℝ)*((t*b:ℕ):ℝ)) := by
  have big : 1 ≤ (Fintype.card A:ℝ)^b :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos))
  obtain ⟨s⟩ := Scale.choose g big (half_pos fee)
  obtain ⟨K,pace⟩ := Lags.pace speed
  let r := ε/(6*s.factor)
  have positive := s.factor_pos
  have pr : 0 < r := div_pos fee (by positivity)
  obtain ⟨x,hx,h⟩ := Lags.sparse p (by norm_num : (0:ℝ) < 8) pr K
  obtain ⟨k,threshold⟩ := eventually_atTop.1 s.eventual
  refine ⟨min x r,lt_min hx pr,?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with t large pt
  have high := threshold (t*b) (large.trans (Nat.le_mul_of_pos_right t pb))
  obtain ⟨panel⟩ := s.panel (dictionary f c b t) (size A b t pb) high
  intro Ω X fintype space N m count q e d cheap low
  have costs := h (Nat.mul_pos pt pb) count (rows panel) pace q e (cheap.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  have tail := low.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (by positivity : 0 ≤ (m:ℝ)*((t*b:ℕ):ℝ)))
  refine (d.total panel a hp positive.le).trans (add_le_add le_rfl ?_)
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left tail (by norm_num : (0:ℝ) ≤ 2))
      costs) positive.le)).trans_eq ?_
  unfold r
  field_simp
  ring

end CutOverlaps.Dictionary.Affine

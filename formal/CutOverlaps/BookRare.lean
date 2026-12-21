import CutOverlaps.BookMean

/-! Small expected size of the exceptional set together
with small dispersion outside it forces small entropy.
The bound is uniform over all auxiliary experiments. -/

noncomputable section
open Filter MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary
open Lags

universe u v w

variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [AddCommMonoid E] {τ : A → ℝ} {B ε : ℝ}

theorem rare (p : Process A) (g : Gauge E) (speed : ∀ a, 0 < τ a)
    (big : 1 ≤ B) (fee : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ {I : Type u} {Ω : Type v} {X : Type w}
      [Fintype I] [Fintype Ω] [MeasurableSpace X] {N m : ℕ},
      (Fintype.card I:ℝ) ≤ B*n → (N:ℝ) ≤ 8*((m:ℝ)*n) →
      ∀ {v : Word A n → I → E} {q : Schedule Ω N n m} {e : Experiment p Ω X},
      ∀ d : Test q e g v τ, q.cost e ≤ η*N → d.lost ≤ η*((m:ℝ)*n) →
        d.reward ≤ ε*((m:ℝ)*n) := by
  obtain ⟨s⟩ := Scale.choose g big (half_pos fee)
  obtain ⟨K,pace⟩ := Lags.pace speed
  let r := ε/(4*s.factor)
  have positive := s.factor_pos
  have pr : 0 < r := div_pos fee (by positivity)
  obtain ⟨a,ha,h⟩ := Lags.sparse p (by norm_num : (0:ℝ) < 8) pr K
  refine ⟨min a r,lt_min ha pr,?_⟩
  filter_upwards [s.eventual,eventually_gt_atTop 0] with n enough pn
  intro I Ω X inst fintype space N m size count v q e d cheap low
  obtain ⟨b,control⟩ := s.words v size enough
  have cost := h pn count b pace q e (cheap.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  have inside := low.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (by positivity : 0 ≤ (m:ℝ)*n))
  refine (d.average control).trans ?_
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (add_le_add inside cost) positive.le)).trans_eq ?_
  unfold r
  field_simp
  ring

end CutOverlaps.Dictionary

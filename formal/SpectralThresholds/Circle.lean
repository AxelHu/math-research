import SpectralThresholds.Ergodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.AddCircle

/-! The actual circle multiplier and its first character. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function
open scoped Topology

abbrev Torus := AddCircle (1 : ℝ)

def times (b : ℕ) (x : Torus) : Torus := b • x

def first (x : Torus) : ℂ := (AddCircle.toCircle x : ℂ)

lemma first_injective : Injective first :=
  Circle.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)

variable {μ : Measure Torus} {b : ℕ}

lemma first_coordinate (hb : 2 ≤ b) (h : MeasurePreserving (times b) μ μ) :
    Coordinate μ (times b) b first := by
  refine ⟨h, hb, ?_, fun x => Circle.norm_coe _, ?_⟩
  · have hc : Continuous first := continuous_subtype_val.comp AddCircle.continuous_toCircle
    exact hc.aestronglyMeasurable
  · intro x
    rw [first, times, AddCircle.toCircle_nsmul, Circle.coe_pow]
    rfl

lemma iter_times (b n : ℕ) (x : Torus) : (times b)^[n] x = b^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, pow_succ', mul_smul, times]

lemma rational_of_period {x : Torus} (hb : 2 ≤ b) {n : ℕ} (hn : 0 < n)
    (hp : (times b)^[n] x = x) : ∃ q : ℚ, ((q : ℝ) : Torus) = x := by
  have hpow : 1 < b^n := one_lt_pow₀ hb hn.ne'
  have ht : (b^n-1) • x = 0 := by
    rw [sub_nsmul x hpow.le, one_smul, ← iter_times, hp, add_neg_cancel]
  have hpos := Nat.sub_pos_of_lt hpow
  obtain ⟨m, _, he⟩ := (AddCircle.nsmul_eq_zero_iff hpos).mp ht
  refine ⟨(m : ℚ) / ((b^n-1 : ℕ) : ℚ), ?_⟩
  simpa only [Rat.cast_div, Rat.cast_natCast, mul_one] using he

variable [IsProbabilityMeasure μ]

theorem rational_of_summable (hb : 2 ≤ b) (h : MeasurePreserving (times b) μ μ)
    (hs : Summable (bestSq μ (times b) first)) :
    ∀ᵐ x ∂μ, ∃ q : ℚ, ((q : ℝ) : Torus) = x := by
  filter_upwards [periodic_of_summable (first_coordinate hb h) first_injective hs]
    with x hx
  obtain ⟨_, hn, hp⟩ := hx
  exact rational_of_period hb hn hp

theorem rational_of_ergodic (hb : 2 ≤ b) (h : Ergodic (times b) μ)
    (hs : Tendsto (fun m : ℕ => (m : ℝ) * bestSq μ (times b) first m) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∃ q : ℚ, ((q : ℝ) : Torus) = x := by
  have hd : Tendsto (fun j : ℕ => (2:ℝ)^j * bestSq μ (times b) first (2^j))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
      hs.comp (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide))
  filter_upwards [periodic_ergodic (first_coordinate hb h.toMeasurePreserving)
    first_injective h hd] with x hx
  obtain ⟨_, hn, hp⟩ := hx
  exact rational_of_period hb hn hp

end SpectralThresholds

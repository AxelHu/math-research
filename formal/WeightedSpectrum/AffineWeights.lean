import WeightedSpectrum.AffineCertificate

/-! The two uniform digit laws and the change of weights in the
order-1/17 estimate. The tilt need only be a subprobability. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open Finset Letter
variable (S : System)

def alphabet : Finset Letter :=
  (range S.b).image high ∪ (range S.d).image low

@[simp] theorem mem_alphabet {e : Letter} : e ∈ S.alphabet ↔ S.valid e := by
  cases e <;> simp [alphabet]

theorem alphabet_sum (f : Letter → ℝ) :
    ∑ e ∈ S.alphabet, f e = (∑ j ∈ range S.b, f (high j)) + ∑ i ∈ range S.d, f (low i) := by
  have hd : Disjoint ((range S.b).image high) ((range S.d).image low) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨_, _, rfl⟩ := mem_image.mp he
    obtain ⟨_, _, heq⟩ := mem_image.mp hf
    cases heq
  rw [alphabet, sum_union hd, sum_image, sum_image]
  · intro i _ j _ he
    exact Letter.low.inj he
  · intro i _ j _ he
    exact Letter.high.inj he

@[simp] def factor : Letter → ℝ
  | high _ => S.highRatio
  | low _ => S.lowRatio

@[simp] def letterMass (u v : ℝ) : Letter → ℝ
  | high _ => u / S.b
  | low _ => v / S.d

def weight (u v : ℝ) (w : Word) : ℝ := (u/S.b)^(highs w) * (v/S.d)^(lows w)

theorem sum_mass (u v : ℝ) : ∑ e ∈ S.alphabet, S.letterMass u v e = u + v := by
  have hb := S.b_real.ne'
  have hd := S.d_real.ne'
  rw [alphabet_sum]
  simp only [letterMass, sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem letterMass_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (e : Letter) :
    0 ≤ S.letterMass u v e := by cases e <;> simp only [letterMass] <;> positivity

theorem weight_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (w : Word) :
    0 ≤ S.weight u v w := by unfold weight; positivity

@[simp] theorem weight_nil (u v : ℝ) : S.weight u v [] = 1 := by simp [weight]

theorem weight_cons (u v : ℝ) (e : Letter) (w : Word) :
    S.weight u v (e :: w) = S.letterMass u v e * S.weight u v w := by
  cases e <;> simp only [weight, letterMass, highs, lows, pow_succ] <;> ring

theorem ratio_cons (e : Letter) (w : Word) :
    S.ratio (highs (e :: w)) (lows (e :: w)) =
      S.factor e * S.ratio (highs w) (lows w) := by
  cases e <;> simp only [ratio, factor, highRatio, lowRatio, highs, lows, pow_succ] <;> ring

theorem tilts_nonneg {α : ℝ} (hα : 0 ≤ α) (hβ : α ≤ 1) :
    0 ≤ S.tiltHigh α ∧ 0 ≤ S.tiltLow α := by
  have h := sub_nonneg.mpr hβ
  unfold tiltHigh tiltLow highRatio lowRatio
  constructor <;> positivity

/-- The integer powers absorb both the cost of the spatial cover
and the contraction at the target exponent. -/
theorem tilt_identity (α : ℝ) (w : Word) :
    S.weight (S.tiltHigh α) (S.tiltLow α) w =
      S.budget (highs w) (lows w)^16 * S.ratio (highs w) (lows w)^11 *
        S.weight α (1-α) w := by
  unfold weight tiltHigh tiltLow highRatio lowRatio ratio budget
  simp only [div_pow, mul_pow, ← pow_mul]
  rw [Nat.mul_comm 16, Nat.mul_comm 16, Nat.mul_comm 11, Nat.mul_comm 11]
  ring

end WeightedSpectrum.Affine.System

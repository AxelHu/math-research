import WeightedSpectrum.AffineCover

/-! The explicit 106-symbol instance. Its upper and lower tests are
rational, including the endpoint powers. No floating point estimates
enter either comparison. -/

noncomputable section
namespace WeightedSpectrum.Affine

namespace System
variable (S : System)

def highRatio : ℝ := (S.a : ℝ) / S.b

def lowRatio : ℝ := 1 / (S.a : ℝ)

def tiltHigh (α : ℝ) : ℝ := α * S.highBudget^16 * S.highRatio^11

def tiltLow (α : ℝ) : ℝ := (1-α) * S.lowBudget^16 * S.lowRatio^11

/-- The exponent 11 is s/c for s = 11/16 and c = 1/16. -/
def UpperTest (α : ℝ) : Prop := S.tiltHigh α + S.tiltLow α ≤ 1

/-- At the one-third high mixture the extra exponent is
(1-s)/c = 5. -/
def LowerTest (α : ℝ) : Prop :=
  1 < α * (1-α)^2 * ((S.a : ℝ)*S.b)^5

end System

namespace Example

def model : System where
  a := 49
  b := 99
  d := 7
  d_two := by decide
  d_lt := by decide
  stable := by decide

def α : ℝ := 1 / 2^61

theorem positive : 0 < α := by unfold α; positivity
theorem small : α < 1 := by norm_num [α]

theorem coprime : Nat.Coprime model.a model.b := by decide
theorem slope_gap : model.a ^ 2 ≠ model.b := by decide
theorem square : model.a = model.d ^ 2 := by decide
theorem alphabet_size : model.b + model.d = 106 := by decide

theorem upper_margin : model.tiltHigh α + model.tiltLow α < 876 / 1000 := by
  norm_num [model, α, System.tiltHigh, System.tiltLow, System.highBudget, System.lowBudget,
    System.highRatio, System.lowRatio]

theorem lower_margin : 116 / 100 < α * (1-α)^2 * ((model.a : ℝ)*model.b)^5 := by
  norm_num [model, α]

theorem upper : model.UpperTest α := upper_margin.le.trans (by norm_num)

theorem lower : model.LowerTest α := lt_trans (by norm_num) lower_margin

end Example
end WeightedSpectrum.Affine

import WeightedSpectrum.FourEntropy

/-! The literal four-symbol data. Rational cover costs avoid rounding
a real exponent. U and V are the costs per binary place and record low. -/

noncomputable section
namespace WeightedSpectrum.Four.Example
open Letter

def model : System where
  a := 4294967295
  k := 32
  two := by decide
  lt := by decide

def m : ℕ := 2^22

theorem m_eq : m = 2^22 := rfl
theorem m_val : m = 4194304 := by decide
attribute [irreducible] m

def pH : ℝ := 1/2^109
def pM : ℝ := (1-6/(m : ℝ))/4
def pL : ℝ := 1-pH-pM

def prob : Letter → ℝ
  | high => pH
  | low => pL
  | bit _ => pM/2

theorem prob_pos (e : Letter) : 0 < prob e := by
  cases e <;> norm_num [prob, pH, pL, pM, m_val]

def law : Law where
  prob := prob
  pos := prob_pos
  total := by rw [alphabet_sum]; simp only [prob, pL]; ring

def costs : Costs model where
  U := 2/(1-1/(3*2^25))
  V := 3*2^25
  u_two := by norm_num
  v_one := by norm_num
  v_le := by norm_num [model]
  test := by norm_num

theorem tilt_pos (e : Letter) : 0 < costs.tilt law e := costs.tilt_pos law e

theorem tilt_total :
    ∑ e ∈ alphabet, costs.tilt law e < 1 := by
  rw [alphabet_sum]
  norm_num [Costs.tilt, Costs.budget, costs, law, prob, pH, pM, pL, m_val,
    System.factor, System.b, model]

theorem upper : costs.Test law := tilt_total.le

theorem upper_bound {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    (h : model.Stationary law μ) : Affine.upperDimension μ ≤ 7/8 :=
  h.dimension_bound upper

end WeightedSpectrum.Four.Example

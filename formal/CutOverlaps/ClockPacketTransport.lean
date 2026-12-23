import CutOverlaps.ClockPacketPrimitive

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

/-- All output distances in this comparison are divided by a common mesh.
The slope may be of either sign. -/
structure Scale (K a : ℝ) (F V : ℝ → ℝ) : Prop where
  pos : 0 < a
  big : 1 ≤ K
  slope : ∀ x ∈ Line.segment, |V x| ≤ K*a
  inverse : ∀ x ∈ Line.segment, ∀ y ∈ Line.segment, a*|x-y| ≤ |F x-F y|
  swing : ∀ x ∈ Line.segment, ∀ y ∈ Line.segment, |V x-V y| ≤ K*a*|x-y|
  error : ∀ x ∈ Line.segment, ∀ y ∈ Line.segment,
    |F x-F y-V x*(x-y)| ≤ K*a*|x-y| * |x-y|

def trial (r : ℝ) (g V : ℝ → ℝ) (d x : ℝ) :=
  V x * primitive r g x + d * delta r g x

variable {r a K d e M : ℝ} {g V F : ℝ → ℝ} (t : Test r g) (s : Scale K a F V)

include t s
theorem trial_bound (upper : a*r ≤ M) {x : ℝ} (hx : x ∈ Line.segment) (hd : |d| ≤ K) :
    |trial r g V d x| ≤ 2*K*M + 4*K := by
  have p := zero_lt_one.trans_le s.big
  unfold trial
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h := mul_le_mul (s.slope x hx) (t.bound_p x) (abs_nonneg _) (mul_nonneg p.le s.pos.le)
  have b := mul_le_mul hd (t.delta_bound x) (abs_nonneg _) p.le
  linarith only [h,b,mul_le_mul_of_nonneg_left upper p.le]

theorem trial_error {x y : ℝ} (hx : x ∈ Line.segment) (hy : y ∈ Line.segment)
    (he : |e| ≤ K) :
    |trial r g V d x - trial r g V e y - delta r g x * (F x + d - (F y + e))| ≤
      K*a*((2*|x-y|/r)*|x-y|) + K*a*|x-y| * (2*r) +
        4*(K*a*|x-y| * |x-y|) + K*(2*|x-y|/r) := by
  have kp := zero_lt_one.trans_le s.big
  have ap := s.pos
  have calc_eq :
      trial r g V d x - trial r g V e y - delta r g x * (F x + d - (F y + e)) =
        V x * (primitive r g x - primitive r g y - delta r g x * (x-y)) +
        (V x - V y) * primitive r g y +
        (-delta r g x) * (F x - F y - V x * (x-y)) +
        e * (delta r g x - delta r g y) := by
    unfold trial
    ring
  rw [calc_eq]
  have h₁ := mul_le_mul (s.slope x hx) (t.remainder x y) (abs_nonneg _)
    (mul_nonneg kp.le ap.le)
  have h₂ := mul_le_mul (s.swing x hx y hy) (t.bound_p y) (abs_nonneg _)
    (mul_nonneg (mul_nonneg kp.le ap.le) (abs_nonneg _))
  have h₃ := mul_le_mul (t.delta_bound x) (s.error x hx y hy) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
  have h₄ := mul_le_mul he ((le_div_iff₀ t.pos).mpr (t.delta_speed x y)) (abs_nonneg _) kp.le
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rwa [abs_mul]
  · rwa [abs_mul]
  · rwa [abs_mul,abs_neg]
  · rwa [abs_mul]

end DistinctPressure.PacketGain.Clock

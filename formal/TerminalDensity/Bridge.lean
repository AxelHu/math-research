import TerminalDensity.Holes

/-! Integration over a short or long gap. In a long gap the
unreflected part cancels the terminal portion of the row. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks

variable (s : Ranks)

def spent (y : ℝ) : ℝ := cum s.p s.X y + cum s.p s.R y

theorem spent_diff (a b : ℝ) :
    s.spent b - s.spent a = ∫ y in a..b, rate s.p s.X y + rate s.p s.R y := by
  rw [intervalIntegral.integral_add (rate_integrable s.spatial s.p a b)
    (rate_integrable s.R_profile s.p a b), ← cum_diff s.spatial, ← cum_diff s.R_profile]
  unfold spent
  ring

theorem spent_ii (a b : ℝ) :
    IntervalIntegrable (fun y => rate s.p s.X y + rate s.p s.R y) volume a b :=
  (rate_integrable s.spatial _ a b).add (rate_integrable s.R_profile _ a b)

namespace Gap

variable {s : Ranks} {l r : ℝ} (g : s.Gap l r)
include g

theorem front (h : 2*l ≤ r) :
    s.spent r - s.spent (2*l) ≤ cum s.p s.A r - cum s.p s.A (2*l) := by
  rw [s.spent_diff, cum_diff s.input]
  exact mono_interval h (s.spent_ii _ _) (rate_integrable s.input _ _ _) g.first_half

theorem back :
    s.spent (2*r) - s.spent (max (2*l) r) + cum s.p s.A (2*r-max (2*l) r)
      ≤ (2*r-max (2*l) r) * s.p := by
  let a := max (2*l) r
  have har : a ≤ 2*r := max_le (by linarith [g.lt]) (by linarith [g.ln, g.lt])
  have hr : IntervalIntegrable (fun y => rate s.p s.A (2*r-y)) volume a (2*r) := by
    exact rate_integrable (F := fun i y => s.A i (2*r-y))
      (fun i => (s.input i).reflect r) _ _ _
  have he : (∫ y in a..(2*r), rate s.p s.X y + rate s.p s.R y + rate s.p s.A (2*r-y)) ≤
      ∫ _ in a..(2*r), (s.p : ℝ) :=
    mono_interval har ((s.spent_ii a (2*r)).add hr) intervalIntegrable_const g.second_half
  rw [intervalIntegral.integral_add (s.spent_ii a (2*r)) hr, ← s.spent_diff,
    intervalIntegral.integral_comp_sub_left, ← cum_diff s.input, sub_self, cum_zero,
    sub_zero, intervalIntegral.integral_const, smul_eq_mul] at he
  exact he

theorem bridge :
    s.p * (r-l) - (s.spent (2*r) - s.spent (2*l)) ≥
      (2*s.q - s.p) * min l (r-l) := by
  have hp := g.back
  rcases le_total (2*l) r with h | h
  · rw [max_eq_right h, show 2*r-r = r by ring] at hp
    rw [min_eq_left (by linarith : l ≤ r-l)]
    have ht := s.base (2*l) ⟨by linarith [g.ln], h.trans g.rb⟩
    linarith only [ht, hp, g.front h]
  · rw [max_eq_left h] at hp
    rw [min_eq_right (by linarith : r-l ≤ l)]
    have ht := s.base (2*r-2*l) ⟨by linarith [g.lt], by linarith [g.rb]⟩
    linarith only [ht, hp]

end Gap
end TerminalDensity.Ranks

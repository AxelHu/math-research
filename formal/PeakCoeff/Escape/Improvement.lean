import PeakCoeff.Escape.Spacing
import PeakCoeff.Escape.Slope

/-! A strict lower bound for the maximizing average at a crossing
of neighbouring pure periodic averages. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real

def pure (s : ℕ) (δ : ℝ) (r : ℕ) :=
  reward s δ (fixed s r)/(r:ℝ)
def pairedMean (s : ℕ) (δ : ℝ) (r : ℕ) :=
  (reward s δ (mixed s r (r+2))+reward s δ (mixed s (r+2) r)) /
    ((r:ℝ)+(↑(r+2:ℕ):ℝ))

variable {s r : ℕ} {δ : ℝ} (hs : 3≤s)
include hs

theorem displacement_improvement {x y u v : ℝ} (hx : argument s δ x∈smallArc s)
    (hy : argument s δ y∈smallArc s) (hu : 0<u-v) (h : (s:ℝ)^2*(u-v)<y-x) :
    reward s δ y+reward s δ v < reward s δ x+reward s δ u := by
  have hp := positive hs
  have h₁ := steep hs hx hy (sub_pos.mp (lt_trans (by positivity) h))
  have h₂ := (abs_le.mp (return_lipschitz hs δ u v)).1
  rw [abs_of_pos hu] at h₂
  have h₃ := mul_lt_mul_of_pos_left h (factor_pos hs)
  rw [←mul_assoc,show factor s*(s:ℝ)^2=2*rate s from
    div_mul_cancel₀ _ (by positivity)] at h₃
  linarith only [h₁,h₂,h₃]

theorem pair_gain (hr : 0<r) (hx : argument s δ (mixed s r (r+2))∈smallArc s)
    (hy : argument s δ (fixed s r)∈smallArc s) :
    reward s δ (fixed s r)+reward s δ (fixed s (r+2)) <
      reward s δ (mixed s r (r+2))+reward s δ (mixed s (r+2) r) := by
  have h := spacing_ratio hs hr
  exact displacement_improvement hs hx hy h.1 h.2

theorem at_crossing (hr : Odd r) (hx : argument s δ (mixed s r (r+2))∈smallArc s)
    (hy : argument s δ (fixed s r)∈smallArc s) (he : pure s δ r = pure s δ (r+2)) :
    pure s δ r < pairedMean s δ r ∧
    2*mean s δ + 2*pairedMean s δ r ≤ average s (-angle s+δ) := by
  have hn : Odd (r+2) := hr.add_even (by decide)
  have hp : (0:ℝ)<r := by exact_mod_cast hr.pos
  have hq : (0:ℝ)< (↑(r+2:ℕ):ℝ) := by positivity
  constructor
  · rw [pairedMean,lt_div_iff₀ (add_pos hp hq),mul_add]
    have hv (i : ℕ) (hi : (0:ℝ) < i) :
        pure s δ i * (i:ℝ)=reward s δ (fixed s i) := div_mul_cancel₀ _ hi.ne'
    rw [hv _ hp,he,hv _ hq]
    exact pair_gain hs hr.pos hx hy
  · unfold pairedMean
    rw [←mul_div_assoc]
    exact mixed_average hs δ hr hn

end PeakEscape

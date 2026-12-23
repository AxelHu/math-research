import CutOverlaps.PacketGainListMetric

/-! At a wrong acceptance, both the position of the witness and
the logarithmic derivative are controlled at the input point. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components TestGeometry

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {P G : ℝ → ℝ}
    (d : Distortion.Data f Line.segment) {y z : ℝ}

variable {J : ℝ → ℝ} {W C u δ ρ : ℝ}

def discrepancy (J P : ℝ → ℝ) (t : ℝ) := dist (J t) (P t)

def correction (J P : ℝ → ℝ) (t : ℝ) :=
  radial (discrepancy J P t) - radial (deriv P t)

structure Band (J P G : ℝ → ℝ) (y W C u δ ρ : ℝ) : Prop where
  lower : ‖deriv (P ∘ G) y‖ * u ≤ W * discrepancy J P (G y)
  upper : discrepancy J P (G y) ≤ C * ‖deriv (P ∘ G) y‖ * u
  relative : ρ ≤ discrepancy J P (G y) * δ

def error (D L C : ℝ) := 4 + L*(2*D*C)

include d in
theorem Spells.read_comp (p : Spells f P) (g : Spells f G) (hy : y ∈ Line.segment) :
    radial (deriv (P ∘ G) y) = radial (deriv P (G y)) + radial (deriv G y) := by
  have inside := g.forward d hy
  rw [deriv_comp _ (p.smooth d inside) (g.smooth d hy),radial,radial,radial,
    norm_mul,Real.log_mul (p.live d inside).ne' (g.live d hy).ne',add_div]

theorem single (p : Spells f P) (g : Spells f G)
    (hy : y ∈ Line.segment) (hz : z ∈ Line.segment)
    (pos : 0 < u) (short : u ≤ δ) (small : δ ≤ 1/2) (pw : 0 ≤ W) (pc : 0 ≤ C)
    (band : Band J P G y W C u δ ρ) (match' : dist (J (G y)) (P (G z)) < ρ) :
    u ≤ 2*W*d.maximum*dist z y ∧ dist z y ≤ 2*d.maximum*C*u ∧
      |radial (deriv G y) + radial (dist z y) - correction J P (G y)| ≤
        error d.maximum (d.rate / Real.log 2) C * δ := by
  have full := p.compose g
  have nn := zero_le_one.trans d.large
  have near : dist (discrepancy J P (G y)) (dist ((P ∘ G) z) ((P ∘ G) y)) ≤
      discrepancy J P (G y) * δ := by
    rw [Real.dist_eq]
    exact (abs_dist_sub_le _ _ _).trans (match'.le.trans band.relative)
  obtain ⟨positive,far,close,rad⟩ := secant_bounds (full.live d hy) pos nn pw
    band.lower band.upper small near (full.scale d hy hz)
  refine ⟨far,close,?_⟩
  have localCost := full.log_secant d hy hz positive
  rw [p.read_comp d g hy] at localCost
  have cost := localCost.trans (mul_le_mul_of_nonneg_left
    (close.trans (mul_le_mul_of_nonneg_left short (by positivity)))
      (div_nonneg d.rate_nonneg log_two_pos.le))
  rw [correction,error]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp cost).2,(abs_le.mp rad).2],
    by linarith only [(abs_le.mp cost).1,(abs_le.mp rad).1]⟩

end DistinctPressure.PacketGain.Probe

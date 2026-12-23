import CutOverlaps.PacketGainListSingle

/-! Two accepted witnesses in one short input interval and one
gate-label cell force their derivative readings into a common
short interval. This comparison never conditions on the gate scale. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components TestGeometry

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {P G : ℝ → ℝ}
    (d : Distortion.Data f Line.segment) {y z : ℝ}

variable {J H : ℝ → ℝ} {W C u δ ρ L w : ℝ}

def cost (D R C L W : ℝ) := 2 * error D R C + (L+R) + 4*W*D

theorem compare (p : Spells f P) (g : Spells f G) (h : Spells f H)
    (hy : y ∈ Line.segment) (hz : z ∈ Line.segment) (hw : w ∈ Line.segment)
    (pos : 0 < u) (short : u ≤ δ) (small : δ ≤ 1/2) (pw : 0 ≤ W) (pc : 0 ≤ C)
    (first : Band J P G y W C u δ ρ) (second : Band J P H y W C u δ ρ)
    (match₁ : dist (J (G y)) (P (G z)) < ρ) (match₂ : dist (J (H y)) (P (H w)) < ρ)
    (input : dist z w ≤ u*δ) (same : dist (G y) (H y) ≤ δ)
    (localize : |radial (discrepancy J P (G y))-radial (discrepancy J P (H y))| ≤ L*δ) :
    |radial (deriv G y) - radial (deriv H y)| ≤
      cost d.maximum (d.rate / Real.log 2) C L W * δ := by
  obtain ⟨a,_,e⟩ := single d p g hy hz pos short small pw pc first match₁
  obtain ⟨b,_,v⟩ := single d p h hy hw pos short small pw pc second match₂
  have nn := zero_le_one.trans d.large
  have near : dist (dist z y) (dist w y) ≤ u*δ := by
    rw [Real.dist_eq]
    exact (abs_dist_sub_le _ _ _).trans input
  have tails := radial_close pos (by positivity) a b near
  have gates := (p.log_slope d (h.forward d hy) (g.forward d hy)).trans
    (mul_le_mul_of_nonneg_left same (div_nonneg d.rate_nonneg log_two_pos.le))
  unfold correction at e v
  unfold cost
  exact abs_le.mpr
    ⟨by linarith only [(abs_le.mp e).1,(abs_le.mp v).2,(abs_le.mp tails).2,
         (abs_le.mp gates).2,(abs_le.mp localize).1],
     by linarith only [(abs_le.mp e).2,(abs_le.mp v).1,(abs_le.mp tails).1,
         (abs_le.mp gates).1,(abs_le.mp localize).2]⟩

end DistinctPressure.PacketGain.Probe

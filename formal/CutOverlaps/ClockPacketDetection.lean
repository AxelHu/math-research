import CutOverlaps.ClockPacketResponse

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

theorem near_mesh {E w P y x d : ℝ} (ep : 0 < E)
    (h : |x+d-P/E| ≤ w/4) (near : |y-P| ≤ w*E/8) {j : ℕ} (fine : period j ≤ w*E/8) :
    |x+d-(digit j 0 y:ℝ)*period j/E| ≤ w/2 := by
  let f := (digit j 0 y:ℝ)*period j
  have eq : x+d - f/E = x+d-P/E + (P-f)/E := by ring
  have hol : |(P-f)/E| ≤ w/4 := by
    rw [abs_div,abs_of_pos ep,div_le_iff₀ ep]
    have b := (rounding j y).trans fine
    unfold f
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp near).2,(abs_le.mp b).1],
      by linarith only [(abs_le.mp near).1,(abs_le.mp b).2]⟩
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  linarith only [h,hol]

variable {K₀ : Set unitInterval} {q : Source K₀}
    {K a u r d M η α E : ℝ} {P Q g F V : ℝ → ℝ}

theorem detect (t : Test r g) (s : Scale K a F V) (fit : Fit K u a r)
    (cap : a*r ≤ M) (pη : 0 < η) (good : η ≤ ∫ x, delta r g (q.output x) ∂q.paths)
    (low : α ≤ |d|) (high : |d| ≤ K) (cost : error K u ≤ α*η/2)
    (ep : 0 < E) {j : ℕ} (fine : period j ≤ u*E/8)
    (left : ∀ x ∈ Line.segment, F x = P x/E)
    (right : ∀ x ∈ Line.segment, |F x + d - Q x/E| ≤ u/4) :
    Responds q P Q j (u*E/8) (credit K M η α) := by
  obtain ⟨h,unit,hit⟩ := encode t s fit cap (fun i => (i:ℝ)*period j/E)
  have pm := (mul_pos s.pos t.pos).trans_le cap
  obtain ⟨it,gap⟩ := signed_mean q t s.big pm pη good low cost
  have hp := mul_pos (by norm_num : (0:ℝ)<2) (ceiling_pos s.big pm)
  have both (x) (hx : x ∈ Line.segment) (y z : ℝ)
      (hy : |y-P x| ≤ u*E/8) (hz : |z-Q x| ≤ u*E/8) :
      |2*ceiling K M*(h (digit j 0 z)-h (digit j 0 y)) - d*delta r g x| ≤ error K u := by
    have l : |F x+0-P x/E| ≤ u/4 := by
      rw [left x hx,add_zero,sub_self,abs_zero]
      exact div_nonneg fit.pos.le (by norm_num)
    have b := hit _ x 0 hx ((abs_zero.le.trans zero_le_one).trans s.big)
      (near_mesh ep l hy fine)
    have c := hit _ x d hx high (near_mesh ep (right x hx) hz fine)
    unfold trial at b c
    unfold error
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp c).1,(abs_le.mp b).2],
      by linarith only [(abs_le.mp c).2,(abs_le.mp b).1]⟩
  rcases le_total 0 d with pd|nd
  · refine ⟨h,_,unit,it,gap,?_⟩
    intro x hx y z hy hz
    rw [signed,abs_of_nonneg pd,div_le_iff₀ hp]
    linarith only [(abs_le.mp (both x hx y z hy hz)).1]
  refine ⟨fun i => 1-h i,_,?_,it,gap,?_⟩
  · intro i
    exact ⟨sub_nonneg.mpr (unit i).2,sub_le_self _ (unit i).1⟩
  intro x hx y z hy hz
  rw [signed,abs_of_nonpos nd,div_le_iff₀ hp]
  linarith only [(abs_le.mp (both x hx y z hy hz)).2]

end DistinctPressure.PacketGain.Clock

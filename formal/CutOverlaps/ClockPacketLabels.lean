import CutOverlaps.ClockPacketCompatibility

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open scoped Classical

theorem choose_values {X : Type*} (possible : X → ℝ → Prop)
    {B ε : ℝ} (bp : 0 < B) (bounded : ∀ x z, possible x z → |z| ≤ B)
    (agree : ∀ x z w, possible x z → possible x w → |z-w| ≤ ε) :
    ∃ f : X → ℝ, (∀ x, f x ∈ Icc 0 1) ∧
      ∀ x z, possible x z → |2*B*f x-B-z| ≤ ε := by
  let c : X → ℝ := fun x => if ok : ∃ z, possible x z then ok.choose else 0
  have small (x) : |c x| ≤ B := by
    unfold c
    split
    · exact bounded _ _ (Exists.choose_spec _)
    · exact (abs_zero.le.trans bp.le)
  refine ⟨fun x => (c x+B)/(2*B),?_,?_⟩
  · intro x
    have h := abs_le.mp (small x)
    exact ⟨div_nonneg (by linarith only [h.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith only [h.2])⟩
  intro x z p
  have ok : ∃ w, possible x w := ⟨z,p⟩
  rw [mul_div_cancel₀ _ (by positivity),add_sub_cancel_right]
  apply agree _ _ _ _ p
  rw [show c x = ok.choose from dif_pos ok]
  exact ok.choose_spec

variable {r a K u d M : ℝ} {g V F : ℝ → ℝ}

def ceiling (K M : ℝ) := 2*K*M + 4*K

theorem ceiling_pos (p : 1 ≤ K) (q : 0 < M) : 0 < ceiling K M := by
  have := zero_lt_one.trans_le p
  unfold ceiling
  positivity

/-- One test on the observed integer cells serves every member of
both children. The formula also covers the ends of the interval. -/
theorem encode (t : Test r g) (s : Scale K a F V) (fit : Fit K u a r)
    (cap : a*r ≤ M) (f : ℤ → ℝ) :
    ∃ h : ℤ → ℝ, (∀ i, h i ∈ Icc 0 1) ∧
      ∀ i x d, x ∈ Line.segment → |d| ≤ K → |F x+d-f i| ≤ u/2 →
        |2*ceiling K M*h i-ceiling K M-trial r g V d x| ≤ bill K*u := by
  let possible (i : ℤ) (z : ℝ) := ∃ x d, x ∈ Line.segment ∧ |d| ≤ K ∧
    |F x+d-f i| ≤ u/2 ∧ z = trial r g V d x
  have bp := ceiling_pos s.big ((mul_pos s.pos t.pos).trans_le cap)
  have bounded : ∀ i z, possible i z → |z| ≤ ceiling K M := by
    rintro i _ ⟨x,d,hx,hd,_,rfl⟩
    exact trial_bound t s cap hx hd
  have agree : ∀ i z w, possible i z → possible i w → |z-w| ≤ bill K*u := by
    rintro i _ _ ⟨x,d,hx,hd,p,rfl⟩ ⟨y,e,hy,he,q,rfl⟩
    refine compatible t s fit hx hy hd he ?_
    have b := abs_sub_le (F x+d) (f i) (F y+e)
    rw [abs_sub_comm (f i)] at b
    linarith only [b,p,q]
  obtain ⟨h,high,hit⟩ := choose_values possible bp bounded agree
  exact ⟨h,high,fun i x d hx hd eq => hit i _ ⟨x,d,hx,hd,eq,rfl⟩⟩

end DistinctPressure.PacketGain.Clock

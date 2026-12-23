import CutOverlaps.ClockPacketDetection
import CutOverlaps.HistoryJetNormalized

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

theorem quadratic {u : ℝ → ℝ} {p : ℝ} (an : AnalyticOnNhd ℝ u Line.segment)
    (change : ∀ x ∈ Line.segment, ∀ y ∈ Line.segment,
      |deriv u x - deriv u y| ≤ p*|x-y|) (np : 0 ≤ p)
    {x y : ℝ} (hx : x ∈ Line.segment) (hy : y ∈ Line.segment) :
    |u x-u y-deriv u x*(x-y)| ≤ p*|x-y| * |x-y| := by
  have z : uIcc x y ⊆ Line.segment := (convex_Icc _ _).ordConnected.uIcc_subset hx hy
  obtain ⟨t,ht,e⟩ := History.Jet.secant (an.differentiableOn.mono z)
    (right_mem_uIcc (a := x) (b := y)) (left_mem_uIcc (a := x) (b := y))
  have h : |t-x| ≤ |x-y| := by
    rcases mem_uIcc.mp ht with h|h
    · exact abs_le.mpr ⟨by linarith [h.1,abs_nonneg (x-y)],by linarith [h.2,neg_le_abs (x-y)]⟩
    exact abs_le.mpr ⟨by linarith [h.1,le_abs_self (x-y)],by linarith [h.2,abs_nonneg (x-y)]⟩
  rw [e,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((change _ (z ht) _ hx).trans
    (mul_le_mul_of_nonneg_left h np)) (abs_nonneg _)

theorem scale_div {F V : ℝ → ℝ} {K a : ℝ} (t : Scale K a F V) {E : ℝ} (pe : 0 < E) :
    Scale K (a/E) (fun x => F x/E) (fun x => V x/E) := by
  refine ⟨div_pos t.pos pe,t.big,?_,?_,?_,?_⟩
  · intro x hx
    rw [abs_div,abs_of_pos pe,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (t.slope x hx) pe.le
  · intro x hx y hy
    rw [←sub_div,abs_div,abs_of_pos pe,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (t.inverse x hx y hy) pe.le
  · intro x hx y hy
    rw [←sub_div,abs_div,abs_of_pos pe,←mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (t.swing x hx y hy) pe.le
  · intro x hx y hy
    rw [←sub_div,div_mul_eq_mul_div,←sub_div,abs_div,abs_of_pos pe,
      ←mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (t.error x hx y hy) pe.le

theorem Scale.enlarge {F V : ℝ → ℝ} {K a L : ℝ} (t : Scale K a F V) (le : K ≤ L) :
    Scale L a F V := by
  have c := mul_le_mul_of_nonneg_right le t.pos.le
  refine ⟨t.pos,t.big.trans le,fun x h => (t.slope x h).trans c,t.inverse,?_,?_⟩
  · exact fun x h y k => (t.swing x h y k).trans (mul_le_mul_of_nonneg_right c (abs_nonneg _))
  exact fun x h y k => (t.error x h y k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right c (abs_nonneg _)) (abs_nonneg _))

end DistinctPressure.PacketGain.Clock

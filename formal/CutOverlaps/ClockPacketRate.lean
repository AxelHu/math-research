import CutOverlaps.ClockPacketVariance
import CutOverlaps.PacketGainChargesNorm
import CutOverlaps.PairSlopes

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase

variable {K : Set unitInterval} (q : Source K)

def charge (a : q.A) := Source.loss (q.f a) 0
def width := ⌊mean q (charge q)⌋₊

/-- Cost per packet measured at the left endpoint. The error D
in bits is uniform over all records and all packet lengths. -/
structure Costs (D m M : ℝ) : Prop where
  bounded : ∀ a, charge q a ∈ Icc m M
  distortion : ∀ a, ∀ t ∈ Line.segment, |Source.loss (q.f a) t - charge q a| ≤ D

theorem pay_pos (a : q.A) : 0 < charge q a := by
  obtain ⟨p,d⟩ := q.sys.slope a 0 Line.origin
  unfold charge Source.loss
  rw [Real.norm_eq_abs]
  exact div_pos (neg_pos.mpr (Real.log_neg p d)) log_two_pos

theorem mean_nonneg : 0 ≤ mean q (charge q) :=
  integral_nonneg fun a => (pay_pos q a).le

theorem width_gap : 0 ≤ mean q (charge q) - width q ∧ mean q (charge q) - width q ≤ 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (mean_nonneg q)),
    by unfold width; linarith only [Nat.lt_floor_add_one (mean q (charge q))]⟩

theorem allowance (a : q.A) (z : ℝ) (hz : z ∈ Line.segment) :
    tolerance (Source.loss (q.f a) z) = |deriv (q.f a) z| := by
  have pos := (q.sys.slope a z hz).1
  rw [Source.loss,Real.norm_eq_abs,tolerance]
  have e : -bits |deriv (q.f a) z| = Pressure.bits |deriv (q.f a) z| := by
    rw [bits,Pressure.bits,neg_div,neg_neg]
  rw [e,pow_bits pos]

variable {q} {D m M : ℝ} (p : Costs q D m M)
include p

theorem Costs.nonneg : 0 ≤ D :=
  (abs_nonneg _).trans (p.distortion (Classical.arbitrary _) 0 Line.origin)

theorem Costs.range (a : q.A) : charge q a ∈ Icc 0 M :=
  ⟨(pay_pos q a).le,(p.bounded a).2⟩

theorem Costs.expectation : mean q (charge q) ∈ Icc m M := by
  constructor
  · simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono (integrable_const m) (Integrable.of_finite (f := charge q) (μ := q.ν))
        (fun x => (p.bounded x).1))
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_mono (Integrable.of_finite (f := charge q) (μ := q.ν)) (integrable_const M)
      (fun x => (p.bounded x).2))

theorem Costs.exponent : q.data.lyapunov ≤ width q + (D+1) := by
  have it := part_mem p.range 0 |>.integrable (by norm_num)
  have h : ∀ w, q.model.observation.speed w ≤ part q (charge q) 0 w + D := by
    intro w
    have high := (le_of_abs_le (p.distortion (w 0) _ (q.model.coded (shift 1 w))))
    exact (sub_le_iff_le_add'.mp high)
  have le := integral_mono q.speed_integrable (it.add (integrable_const D)) h
  simp only [Pi.add_apply] at le
  rw [integral_add it (integrable_const _),part_mean,
    integral_const,probReal_univ,one_smul,q.speed_mean] at le
  linarith only [le,(width_gap q).2]

theorem Costs.letter (a : q.A) {x y : ℝ} (hx : x ∈ Line.segment) (hy : y ∈ Line.segment) :
    tolerance (charge q a + D) * dist x y ≤ dist (q.f a x) (q.f a y) ∧
    dist (q.f a x) (q.f a y) ≤ tolerance (charge q a - D) * dist x y := by
  obtain ⟨t,ht,e⟩ := Line.Swap.secant (q.sys.analytic a) hx hy
  rw [e,←allowance q a t ht]
  obtain ⟨lo,hi⟩ := abs_le.mp (p.distortion a t ht)
  exact ⟨mul_le_mul_of_nonneg_right (tolerance_anti (by linarith only [hi])) dist_nonneg,
    mul_le_mul_of_nonneg_right (tolerance_anti (by linarith only [lo])) dist_nonneg⟩

theorem Costs.product (l : ℕ) (x : Path q.A) {y z : ℝ}
    (hy : y ∈ Line.segment) (hz : z ∈ Line.segment) :
    tolerance (total q (charge q) l x + l*D) * dist y z ≤
      dist (composeMaps q.f l x y) (composeMaps q.f l x z) ∧
    dist (composeMaps q.f l x y) (composeMaps q.f l x z) ≤
      tolerance (total q (charge q) l x - l*D) * dist y z := by
  induction l generalizing y z with
  | zero => simp [composeMaps,tolerance,total]
  | succ l ih =>
    have first := ih (q.sys.forward (x l) hy) (q.sys.forward (x l) hz)
    have last := p.letter (x l) hy hz
    have r : total q (charge q) (l+1) x = total q (charge q) l x + charge q (x l) :=
      Finset.sum_range_succ _ _
    have a : total q (charge q) (l+1) x + (↑(l+1 : ℕ):ℝ)*D =
        (total q (charge q) l x + l*D) + (charge q (x l) + D) := by rw [r,Nat.cast_succ]; ring
    have b : total q (charge q) (l+1) x - (↑(l+1 : ℕ):ℝ)*D =
        (total q (charge q) l x - l*D) + (charge q (x l) - D) := by rw [r,Nat.cast_succ]; ring
    rw [a,b,Grid.tolerance_add _ (charge q (x l) + D),
      Grid.tolerance_add _ (charge q (x l) - D),mul_assoc,mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left last.1 (tolerance_pos _).le).trans first.1,
      first.2.trans (mul_le_mul_of_nonneg_left last.2 (tolerance_pos _).le)⟩

theorem Costs.band {l a b : ℕ} {s β : ℝ} (pos : 0 < s) (rare : l*M^2 ≤ β*s^2)
    (lo : a + s + l * (D + 1) ≤ (l:ℝ) * width q)
    (hi : (l:ℝ) * width q + s + l * (D + 1) ≤ b) :
    ∃ T, Band q l a b T ∧ q.paths.real Tᶜ ≤ β := by
  let c := mean q (charge q)
  let data x := total q (charge q) l x
  let T := {x | |data x - l*c| < s}
  have low : (width q:ℝ) ≤ c := sub_nonneg.mp (width_gap q).1
  have high : c ≤ width q + (1:ℝ) := by unfold c; linarith only [(width_gap q).2]
  have bounds (x : Path q.A) (hx : x ∈ T) :
      (a:ℝ) ≤ data x - l*D ∧ data x + l*D ≤ b := by
    obtain ⟨left,right⟩ := abs_lt.mp (show |data x - l*c| < s from hx)
    have nn : 0 ≤ (l:ℝ) := by positivity
    constructor
    · linarith only [nn,left,lo,mul_le_mul_of_nonneg_left low nn]
    linarith only [right,hi,mul_le_mul_of_nonneg_left high nn]
  refine ⟨T,⟨?_,?_,?_⟩,?_⟩
  · simpa only [T,data,Real.norm_eq_abs] using
      (measurableSet_lt ((total_meas q (charge q) l).sub_const ((l:ℝ)*c)).norm
        (measurable_const (a := s)))
  · intro x hx y hy z hz
    exact (p.product l x hy hz).2.trans (mul_le_mul_of_nonneg_right
      (tolerance_anti (bounds x hx).1) dist_nonneg)
  · intro x hx y hy z hz
    have bound := (mul_le_mul_of_nonneg_right (tolerance_anti (bounds x hx).2) dist_nonneg).trans
      (p.product l x hy hz).1
    rw [tolerance_nat,one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at bound
    exact bound
  have same : Tᶜ = {x | s ≤ |data x - l*c|} := by ext; simp [T]
  rw [same]
  exact concentration p.range pos rare

end DistinctPressure.PacketGain.Clock

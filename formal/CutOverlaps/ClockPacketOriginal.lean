import CutOverlaps.ClockPacketRate
import CutOverlaps.PacketGainReuseOriginal

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Pressure.Interval Components
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} (r : Original G q)

theorem packet_extends (a : q.A) :
    Extends (fun z => (r.piece a).value.val • z) (q.f a) :=
  ⟨fun x => (r.action a x).symm,fun x h => (q.sys.analytic a x h).differentiableAt⟩

theorem loss_eq (f : ℝ → ℝ) (x : ℝ) :
    Source.loss f x = -Pressure.bits |deriv f x| := by
  rw [Source.loss,Real.norm_eq_abs,CutOverlaps.bits,Pressure.bits,neg_div]

theorem length_bounds (a : q.A) :
    (r.piece a).length * (-Pressure.bits G.hi) ≤ charge q a ∧
      charge q a ≤ (r.piece a).length * (-Pressure.bits G.lo) := by
  let g := (r.piece a).value
  let o : unitInterval := ⟨0,Line.origin⟩
  refine ⟨?_,(raw_charge g.property).loss (packet_extends r a) o⟩
  have bound : |deriv (q.f a) 0| ≤ G.hi ^ (r.piece a).length :=
    ((packet_extends r a).deriv_le o).trans (G.family.system.scale_bounds g.property).2
  have b := Pressure.bits_le (q.sys.slope a 0 Line.origin).1 bound
  rw [Pressure.bits_pow] at b
  rw [charge,loss_eq,mul_neg]
  exact neg_le_neg b

include r in
theorem distortion (D : Distortion.Data G.map Line.segment) (a : q.A)
    {x y : ℝ} (hx : x ∈ Line.segment) (hy : y ∈ Line.segment) :
    Source.loss (q.f a) x - Source.loss (q.f a) y ≤ Pressure.bits D.maximum := by
  obtain ⟨w,ext⟩ := spelling (r.piece a).value.property
  have same (t : ℝ) (ht : t ∈ Line.segment) :
      deriv (q.f a) t = deriv (composeMaps G.map (r.piece a).length w) t :=
    ((packet_extends r a).within_eq ⟨t,ht⟩).symm.trans (ext.within_eq ⟨t,ht⟩)
  have cmp := (D.derivatives (r.piece a).length w hx hy).upper
  rw [←same _ hy,←same _ hx,Real.norm_eq_abs,Real.norm_eq_abs] at cmp
  have h := Pressure.bits_le (q.sys.slope a y hy).1 cmp
  rw [Pressure.bits_mul (zero_lt_one.trans_le D.large) (q.sys.slope a x hx).1] at h
  rw [loss_eq,loss_eq]
  linarith only [h]

theorem costs (D : Distortion.Data G.map Line.segment) {u v : ℝ}
    (short : ∀ a, u ≤ (r.piece a).length ∧ ((r.piece a).length:ℝ) ≤ v) :
    Costs q (Pressure.bits D.maximum) (u * (-Pressure.bits G.hi))
      (v * (-Pressure.bits G.lo)) := by
  constructor
  · intro a
    have pos : 0 < -Pressure.bits G.hi := neg_pos.mpr G.family.system.bits_hi_neg
    exact ⟨(mul_le_mul_of_nonneg_right (short a).1 pos.le).trans (length_bounds r a).1,
      (length_bounds r a).2.trans (mul_le_mul_of_nonneg_right (short a).2 (generator_cost_nn G))⟩
  intro a t ht
  exact abs_le.mpr ⟨by unfold charge; linarith only [distortion r D a Line.origin ht],
    distortion r D a ht Line.origin⟩

end DistinctPressure.PacketGain.Clock

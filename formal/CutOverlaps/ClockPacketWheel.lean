import CutOverlaps.ClockPacketPi

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Pressure.Interval History.Cylinder ProbabilityTheory

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m : ℕ} (p : Draw r f g s h)

namespace Draw

abbrev Wheel := Dial s h × p.X
abbrev law₁ : Measure p.Wheel := (dialLaw s h).prod p.μ
abbrev joint (m : ℕ) : Measure (Word p.Wheel m) :=
  Measure.pi fun _ : Fin m => p.law₁

def read (w : p.Wheel) := p.build w.1 w.2

theorem read_preserving : MeasurePreserving p.read p.law₁ q.ν := by
  have meas : Measurable p.read := measurable_of_finite _
  refine ⟨meas,?_⟩
  ext T ht
  let F : q.A → ℝ := T.indicator (fun _ => 1)
  have test := p.law F
  have h : (∫ x, F (p.read x) ∂p.law₁) = ∫ a, F a ∂q.ν := by
    rw [law₁,integral_prod _ Integrable.of_finite]
    exact test.symm
  rw [←integral_map meas.aemeasurable (measurable_of_finite F).aestronglyMeasurable] at h
  haveI : IsProbabilityMeasure (p.law₁.map p.read) := Measure.isProbabilityMeasure_map meas.aemeasurable
  unfold F at h
  simp only [integral_indicator ht,setIntegral_const,smul_eq_mul,mul_one,measureReal_def] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

theorem joint_preserving (m : ℕ) :
    MeasurePreserving (fun w : Word p.Wheel m => p.read ∘ w) (p.joint m) (row q m) := by
  rw [row,row_pi]
  exact repeat_map (read_preserving p) m

def roll (t : Fin (h+1)) (w : p.Wheel) : p.Wheel := ((w.1.1,w.1.2+t),w.2)

theorem roll_preserving (t : Fin (h+1)) : MeasurePreserving (p.roll t) p.law₁ p.law₁ := by
  have meas : Measurable (p.roll t) := measurable_of_finite _
  refine ⟨meas,Measure.ext_of_singleton fun z => ?_⟩
  have pre : p.roll t ⁻¹' {z} = ({z.1.1} ×ˢ {z.1.2-t}) ×ˢ {z.2} := by
    ext x
    change p.roll t x = z ↔ (x.1.1 = z.1.1 ∧ x.1.2 = z.1.2-t) ∧ x.2 = z.2
    rw [eq_sub_iff_add_eq]
    simp [roll,Prod.ext_iff]
  have shape : ({z} : Set p.Wheel) = ({z.1.1} ×ˢ {z.1.2}) ×ˢ {z.2} := by
    simp only [singleton_prod_singleton]
  have same : coin (h+1) {z.1.2-t} = coin (h+1) {z.1.2} := by
    simp [coin,uniformOn_univ]
  rw [Measure.map_apply meas (measurableSet_singleton _),pre,shape,law₁,dialLaw,
    Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,same]

end Draw

end DistinctPressure.PacketGain.Clock

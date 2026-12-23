import CutOverlaps.HistoryScanMarker
import CutOverlaps.ClockPacketAverage

/-! A clock with an initial margin. The independent variable
is the true pair (marker, clock), with all nonclock data in
the remaining finite probability space. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Clock (Dial dialLaw)
open Frame (mark clock)
variable {q : Pack A} {b : A} {s h N : ℕ}

def dial (i b : A) (s h : ℕ) (w : Dial s h) :=
  mark i b s w.1.val ++ List.replicate (s+w.2.val) i

structure Draw (q : Pack A) (i b : A) (s h : ℕ) where
  X : Type
  [space : MeasurableSpace X]
  [atoms : MeasurableSingletonClass X]
  [finite : Fintype X]
  [live : Nonempty X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  rest : X → List A
  build : Dial s h → X → q.R
  word : ∀ z x, q.word (build z x) = dial i b s h z ++ rest x
  law : ∀ F : q.R → ℝ, (∫ a, F a ∂q.ν) =
    ∫ z, ∫ x, F (build z x) ∂μ ∂dialLaw s h

attribute [instance] Draw.space Draw.atoms Draw.finite Draw.live Draw.prob

def Prepared (q : Pack A) (i b : A) (N n s h : ℕ) : Prop :=
  Nonempty (Draw q i b s h) ∧
    (∀ a, n ≤ (q.word a).length ∧ (q.word a).length ≤ N*n) ∧
    Dictionary.price q.ν id ≤ N*n

theorem dial_length (i b : A) (s h : ℕ) (w : Dial s h) :
    (dial i b s h w).length = s+(s+w.2.val) := by
  simp [dial,mark]
  omega

namespace Draw
variable (p : Draw q i b s h)

abbrev Wheel := Dial s h × p.X
abbrev law₁ : Measure p.Wheel := (dialLaw s h).prod p.μ
abbrev joint (m : ℕ) : Measure (Word p.Wheel m) :=
  Measure.pi fun _ : Fin m => p.law₁

def read (w : p.Wheel) := p.build w.1 w.2

theorem read_preserving : MeasurePreserving p.read p.law₁ q.ν := by
  have meas : Measurable p.read := measurable_of_finite _
  refine ⟨meas,?_⟩
  ext T ht
  let F : q.R → ℝ := T.indicator (fun _ => 1)
  have test := p.law F
  have h : (∫ x, F (p.read x) ∂p.law₁) = ∫ a, F a ∂q.ν := by
    rw [law₁,integral_prod _ Integrable.of_finite]
    exact test.symm
  rw [←integral_map meas.aemeasurable (measurable_of_finite F).aestronglyMeasurable] at h
  haveI : IsProbabilityMeasure (p.law₁.map p.read) := Measure.isProbabilityMeasure_map meas.aemeasurable
  unfold F at h
  simp only [integral_indicator ht,setIntegral_const,smul_eq_mul,mul_one,measureReal_def] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

end Draw

end CutOverlaps.History.Sets.Scan

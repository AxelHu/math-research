import CutOverlaps.PlaceSelectPulseRate
import CutOverlaps.PlaceSelectPulseEntropy

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

open scoped ENNReal
variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
    (ν : Measure B) [IsProbabilityMeasure ν]

variable [Nonempty B] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (flat : ∀ b, ν.real {b} = (Fintype.card B:ℝ)⁻¹)
    {F : RealMultipliers.OpenFamily Ω q.map}
    (c : Core F K) (real : q.real) (d : Separated W q K l)

include c real d flat

theorem score {t : ℝ} (many : t*(l:ℝ) ≤ Cylinder.count B) (V : Submodule ℝ ℂ) :
    t ≤ (law W ν).score q.factor q.b V := by
  let p := law W ν
  let f := onQuotient q.factor q.b V
  let r := (finrank ℝ V:ℝ)
  have h : Cylinder.count B ≤ (n:ℝ)*p.rate f + r*l :=
    average (n := n) p f (C := fee n B V K) fun m => by
      simpa only [mul_assoc] using information W ν flat c real d V m
  have rate : 0 ≤ p.rate f := p.rate_nn f
  have hp : 0 < p.chi q.factor := p.chi_pos real
  change t ≤ r + p.rate f / p.chi q.factor
  rw [←sub_le_iff_le_add',le_div_iff₀ hp]
  by_cases ge : t ≤ r
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ge) hp.le).trans rate
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  apply le_of_mul_le_mul_left _ hn
  have size : (n:ℝ)*p.chi q.factor ≤ l := charge W ν real d.low
  have bill := mul_le_mul_of_nonneg_left size (sub_nonneg.mpr (le_of_not_ge ge))
  linarith

end Pulse
end Variation

end CutOverlaps.History.Sets

import CutOverlaps.PlaceSelectLensBudget
import CutOverlaps.PacketGainAngleSampling

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {Γ Y X : Type*} [MeasurableSpace Γ] [MeasurableSpace Y] [Fintype Γ]
    [MeasurableSingletonClass Γ] [Fintype X] [Nonempty X]
    {γ : Measure Γ} {ν : Measure Y} {tail : Y → ℂ} {N T B b c : ℕ}
    {β ε θ C L δ : ℝ} {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {code : Ω₀ → X} {R : Set Ω₀}
    {W H O Q Z : Cells Ω₀} {s : Probe.Sampling μ (W.pair H) γ ν β}
    {q : Gate φ I s.screen.label N T C}


variable {label : Cells Γ} (a : Precision D ε θ)
    (g : Gate φ I label N T C) (ready : Lens.Budget d a C L N T B (Fintype.card X))
    (pc : 0 < C) (inside : ∀ y, tail y ∈ I) (meas : Measurable tail)
    (rich : ∀ y, (D-a.η)*N ≤ entropy γ univ (polar D N (g.read tail y)) label)
    (fresh : Probe.Fresh μ (W.pair H) γ ν)

def screen : Screen γ Y (a.β/2) where
  label := label
  angle y := polar D N (g.read tail y)
  t := (D-a.α)*N
  cap := (D+a.η)*N
  gap := by
    exact mul_lt_mul_of_pos_right
      (by linarith only [a.positive,a.entropy] : D-a.α < D+a.η) (Nat.cast_pos.mpr ready.positive)
  count y := by
    have dim : D = 1 ∨ D = 2 := d.base.shape.imp And.left And.left
    have pos := pc.le
    have cap := polar_card (N := N) (g.read tail y) dim
      (show 0 ≤ 2*C+T by positivity) (g.extent pos (inside y))
    rw [add_mul,Grid.tolerance_add,← mul_assoc]
    have fix : 2*(2*C+T)+3 = 4*C+2*T+3 := by ring
    rw [fix] at cap
    exact (mul_le_mul_of_nonneg_right cap (tolerance_pos _).le).trans ready.cap
  information y := by
    refine le_trans ?_ (rich y)
    linarith only [a.budget ready.room]

def prepare : Probe.Sampling μ (W.pair H) γ ν a.β where
  sample := fresh.sample
  measurable := fresh.measurable
  law := fresh.law
  screen := screen d a g ready pc inside rich
  measurable_mark := Screen.measurable _ (polar_meas _ (g.measure_read meas))

end Lens

end CutOverlaps.History.Sets

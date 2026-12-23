import CutOverlaps.PlaceSelectLocatePlan

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R h C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i q)
    {U W H : List A}

local notation "run" => RealMultipliers.word φ
variable {X : Type*} [Fintype X] [Nonempty X]
    {P : X → List A} {S : Set X} {x₀ : X}
    {lo hi N : ℕ} {ρ : ℝ}

open Probe Cells

variable {Γ Y : Type*} [MeasurableSpace Γ] [MeasurableSpace Y]
    {γ : Measure Γ} {ν : Measure Y} {tail : Y → ℂ} {T : ℕ} {β : ℝ}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {code : Ω₀ → X} {R₀ : Set Ω₀}
    {W₀ H₀ O Q : Cells Ω₀} {s : Probe.Sampling μ (W₀.pair H₀) γ ν β}
    {g : Lens.Gate φ I s.screen.label N T C}
    {d}

def Ready.site (w : Ready d P H (code '' R₀) x₀ C t ρ lo hi N e)
    (start : T+N ≤ lo) (order : lo ≤ hi)
    (resolve : ∀ z ∈ R₀, ∀ y ∈ R₀, (∀ u ∈ I, dist (run (P (code z)) u)
      (run (P (code y)) u) ≤ t) → y ∈ Q.atPoint z)
    (seen : Lens.Reports s O R₀ code (g.forecast tail ∘ join P H) ρ) :
    Lens.Site s g tail Q O R₀ code 4 where
  lo := lo
  hi := hi
  ρ := ρ
  start := start
  order := order
  plan := w.plan
  resolves z hz y hy near := resolve z hz y hy (w.resolve _ _ near)
  seen := seen

end Locate

end CutOverlaps.History.Sets

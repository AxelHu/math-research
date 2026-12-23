import CutOverlaps.HistoryOrientShift
import CutOverlaps.PlaceSelectWatchBoot

/-! Exact probability-preserving cut at the independently selected
selector, dyadic shift, and orientation. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

abbrev selector (J : ℕ) := coin.prod ((Cylinder.coin J).prod coin)

def link (L : Bool → List A) (T : ℕ → Bool → List A) (s : Bool × Fin J × Bool) :=
  L s.1 ++ T s.2.1.val s.2.2

structure Cut (q : Pack A) (L : Bool → List A) (T : ℕ → Bool → List A) (J : ℕ) where
  X : Type
  [mx : MeasurableSpace X]
  [sx : MeasurableSingletonClass X]
  [fx : Fintype X]
  [nx : Nonempty X]
  μ : Measure X
  [px : IsProbabilityMeasure μ]
  Z : Type
  [mz : MeasurableSpace Z]
  [sz : MeasurableSingletonClass Z]
  [fz : Fintype Z]
  [nz : Nonempty Z]
  ν : Measure Z
  [pz : IsProbabilityMeasure ν]
  first : X → List A
  last : Z → List A
  put : (X × Bool × Fin J × Bool) × Z ≃ q.R
  weight : ∀ x s z, q.ν.real {put ((x,s),z)} = μ.real {x} * (selector J).real {s} * ν.real {z}
  shape : ∀ x s z, q.word (put ((x,s),z)) =
    first x ++ (link L T s ++ last z)

attribute [instance] Cut.mx Cut.sx Cut.fx Cut.nx Cut.px Cut.mz Cut.sz Cut.fz Cut.nz Cut.pz


end CutOverlaps.History.Oriented

import CutOverlaps.PlaceSelectLensFit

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


structure Site (s : Probe.Sampling μ (W.pair H) γ ν β)
    (q : Gate φ I s.screen.label N T C) (tail : Y → ℂ) (Q O : Cells Ω₀)
    (R : Set Ω₀) (code : Ω₀ → X) (L : ℝ) where
  lo : ℕ
  hi : ℕ
  ρ : ℝ
  start : T+N ≤ lo
  order : lo ≤ hi
  plan : Family φ I (code '' R) C L ρ lo hi N
  resolves : ∀ z ∈ R, ∀ y ∈ R,
    dist (point (φ := φ) plan.maps plan.norm (code z))
      (point (φ := φ) plan.maps plan.norm (code y)) ≤ tolerance hi → y ∈ Q.atPoint z
  seen : Reports s O R code (q.forecast tail ∘ plan.maps) ρ

def fee (C L : ℝ) (R : ℕ) :=
  4*C*distanceFee d.data.maximum d.data.loss (C^3) C L (C^3*(2*R))

def Site.test (p : Site s q tail Q O R code L)
    (live : 0 < N) (pc : 0 < C) (nn : 0 ≤ L)
    (inside : ∀ y, tail y ∈ I) (meas : Measurable tail)
    (l : Tails ν tail N B β) (marks : ∀ y, s.screen.angle y = polar D N (q.read tail y))
    (size : footprint d.data.maximum (C^3) ≤ b)
    (price : fee d C L (Fintype.card X) ≤ c)
    (limit : listCost T b B c * tolerance s.screen.t ≤ δ/Fintype.card X) :
    Trial s Q O R code (point (φ := φ) p.plan.maps p.plan.norm) δ where
  lo := p.lo
  hi := p.hi
  order := p.order
  narrow := p.plan.narrow
  resolves := p.resolves
  f := q.forecast tail ∘ p.plan.maps
  meas := p.plan.measurable d q inside meas
  ρ := p.ρ
  read := p.seen
  lists := by
    intro k low high i yes
    refine ⟨l.loaded q.level k,l.loaded_meas q.level k,fun g => l.mass (k-q.level g),?_⟩
    intro j ok far near
    have cross := p.plan.crossing d q live p.start pc nn low high i yes j ok far near
    exact cross.compatible d pc.le inside l marks size price limit

end Lens

end CutOverlaps.History.Sets

import CutOverlaps.PacketGainListProducts

/-! Localized products and the tail lists now imply the required
binary tests. No probabilistic acceptance estimate is assumed. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components Phase TestGeometry

variable {Γ Y A : Type*} [MeasurableSpace Γ] [MeasurableSpace Y] [Nonempty A]
    {f : A → ℝ → ℝ} {P J : ℝ → ℝ} {ν : Measure Y} {tail : Y → ℝ}
    {C L W M ρ β : ℝ} {N k V B c b : ℕ} {label : Cells Γ}
    (d : Distortion.Data f Line.segment)

variable {I : Type*} [Fintype I] {U : Set I} {lo hi : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] [Fintype Γ] [MeasurableSingletonClass Γ]
    [Nonempty I] {γ : Measure Γ} {μ : Measure Ω} {code : Ω → I} {D : Set Ω}
    {W H O Q F : Cells Ω} {s : Sampling μ (W.pair H) γ ν β}
    {q : Gate f s.screen.label N V C}

structure Site (s : Sampling μ (W.pair H) γ ν β)
    (q : Gate f s.screen.label N V C) (tail : Y → ℝ) (Q O : Cells Ω)
    (D : Set Ω) (code : Ω → I) (L : ℝ) where
  lo : ℕ
  hi : ℕ
  ρ : ℝ
  start : V+N ≤ lo
  order : lo ≤ hi
  plan : Products f (code '' D) C L ρ lo hi N
  resolves : ∀ z ∈ D, ∀ y ∈ D,
    dist (coordinate plan.maps plan.norm (code z)) (coordinate plan.maps plan.norm (code y))
      ≤ tolerance hi → y ∈ Q.atPoint z
  seen : s.agrees O D code (q.forecast tail ∘ plan.maps) ρ

def singleCost (d : Distortion.Data f Line.segment) (C L : ℝ) (R : ℕ) :=
  cost d.maximum (d.rate / Real.log 2) (C^3) L (C^3*(2*R))

def Site.test (p : Site s q tail Q O D code L)
    (live : 0 < N) (pc : 0 < C) (nn : 0 ≤ L) (rate : (2:ℝ)^L ≤ C)
    (inside : ∀ y, tail y ∈ Line.segment) (meas : Measurable tail)
    (l : ShortTails ν tail N B β) (marks : ∀ y, s.screen.angle y = scalar N (q.read tail y))
    (size : 2*d.maximum*C^3 ≤ b)
    (price : singleCost d C L (Fintype.card I) ≤ c)
    {δ : ℝ} (limit : listSize V b B c * tolerance s.screen.t ≤ δ/Fintype.card I) :
    LocalTest s Q O D code (coordinate p.plan.maps p.plan.norm) δ where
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
    have cross := p.plan.crossing d q live p.start pc nn rate low high i yes j ok far near
    exact cross.compatible d inside l marks size price limit

end DistinctPressure.PacketGain.Probe

import CutOverlaps.HistoryMacroRows

/-! A packing is a bijection from a grouped draw to an actual word
of deterministic length, preserving the atom mass and the product. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

structure Packing (r : Original G q) (p : ℕ) {X : Type} [MeasurableSpace X]
    (μ : Measure X) (U : X → Piece G) where
  put : X ≃ Word q.A p
  mass : ∀ x, μ.real {x} = (Clock.row q p).real {put x}
  shape : ∀ x, U x = r.row (put x)

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} {ν : Measure Y}
    {τ : Measure Z}

variable {r : Original G q} {U : X → Piece G} {V : Y → Piece G}

namespace Packing

def packet (r : Original G q) : Packing r 1 q.ν r.piece :=
  ⟨letter q.A,fun x => (letter_weight q x).symm,fun x => (letter_read r x).symm⟩

def row (r : Original G q) (p : ℕ) : Packing r p (Clock.row q p) r.row :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl⟩

def join (h : Packing r m μ U) (g : Packing r n ν V) :
    Packing r (m+n) (μ.prod ν) (fun z => (U z.1).join (V z.2)) where
  put := (Equiv.prodCongr h.put g.put).trans (seam q.A m n)
  mass := by
    rintro ⟨x,y⟩
    change _ = (Clock.row q (m+n)).real {seam q.A m n (h.put x,g.put y)}
    rw [prod_weight,h.mass,g.mass,seam_weight]
  shape := by
    rintro ⟨x,y⟩
    change (U x).join (V y) = r.row (seam q.A m n (h.put x,g.put y))
    rw [seam_read,h.shape,g.shape]

def reindex (h : Packing r m ν V) (f : X ≃ Y)
    (weight : ∀ x, μ.real {x} = ν.real {f x})
    (agree : ∀ x, U x = V (f x)) : Packing r m μ U :=
  ⟨f.trans h.put,fun x => (weight x).trans (h.mass _),fun x => (agree x).trans (h.shape _)⟩

def resize (h : Packing r m μ U) (length : m = n) : Packing r n μ U := length ▸ h

theorem rolls (h : Packing r m μ U) [IsProbabilityMeasure μ] :
    MeasurePreserving h.put μ (Clock.row q m) := by
  letI := ThreeSegment.row_prob q m
  exact Profile.preserved h.put h.mass

end Packing
end CutOverlaps.History.Macro

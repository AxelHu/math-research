import CutOverlaps.SignalCover

/-! Turn a map constant on spelling rows into a finite
observation without requiring a measurable target alphabet. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Signal
open Cells Decision

variable {Ω M : Type*} [MeasurableSpace Ω] {X : Cells Ω} {code : Ω → M}

theorem range_finite (h : Indexing X code) : (range code).Finite := by
  have step (x : Ω) (V : Set Ω) (same : X.atPoint x = V) (live : V.Nonempty) :
      code live.choose = code x :=
    h x _ (by rw [same]; exact live.choose_spec)
  let rows := X.parts.filter (fun V => V.Nonempty)
  let f (V : ↥rows) := code (Finset.mem_filter.mp V.property).2.choose
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨x,rfl⟩
  have member : X.atPoint x ∈ rows :=
    Finset.mem_filter.mpr ⟨X.finite.mem_toFinset.mpr (mem_range_self x),x,X.mem x⟩
  exact ⟨⟨_,member⟩,step x _ rfl _⟩

def recording (h : Indexing X code) : Cells Ω :=
  byLabel code (fun z => h.side {z}) (range_finite h)

theorem records (h : Indexing X code) : X.refines (recording h) :=
  fun x y hy => h x y hy

theorem recorded {x y : Ω} (h : Indexing X code) :
    y ∈ (recording h).atPoint x ↔ code y = code x := Iff.rfl

end CutOverlaps.Signal

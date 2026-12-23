import CutOverlaps.PlaceSelectPortPrice
import CutOverlaps.HistoryOrientCut

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Port
open Shield Cells Dictionary DistinctPressure.PacketGain

abbrev Selector (j : ℕ) := Bool × Fin j × Bool

/-- The exterior draw uses a clock, three independent recoverers,
one independent derivative selector, a short stopping block and the
middle gate. Only the two stopping records are kept from the public
part of the middle test. -/
structure Kit (A : Type*) (s j t h : ℕ) where
  i : A
  y : A
  a : List A
  B : Fin s → List A
  L : Bool → List A
  T : ℕ → Bool → List A
  H : Split.Draw A
  Γ : Type
  [finite : Fintype Γ]
  [live : Nonempty Γ]
  [meas : MeasurableSpace Γ]
  [points : MeasurableSingletonClass Γ]
  γ : Measure Γ
  [prob : IsProbabilityMeasure γ]
  G : Γ → List A
  U : Type
  [small : Fintype U]
  [inhabited : Nonempty U]
  idx : Γ → U

attribute [instance] Kit.finite Kit.live Kit.meas Kit.points Kit.prob Kit.small Kit.inhabited
namespace Kit

variable {s j t h b E N J M : ℕ} [NeZero s] [NeZero j] (k : Kit A s j t h)
    {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {W : Plan φ I M} (Q : Slotted W.S) (u : Target φ I M n X)
    (κ : Measure X) [IsProbabilityMeasure κ]

abbrev Start := Fin s × Selector j × Fin s × k.H.X
abbrev Y := Clock.Dial t h × k.Start
abbrev Public := Clock.Dial t h × Fin s × Selector j × Fin s × k.U × Fin s
abbrev Z := k.H.X × k.Γ

abbrev beginLaw : Measure k.Start :=
  (Cylinder.coin s).prod ((Oriented.selector j).prod ((Cylinder.coin s).prod k.H.ν))

abbrev ρ : Measure k.Y := (Clock.dialLaw t h).prod k.beginLaw

def outer (z : k.Y) :=
  Scan.dial k.i k.y t h z.1 ++ (k.a ++ k.B z.2.1)

def inner (z : k.Y) :=
  Oriented.link k.L k.T z.2.2.1 ++ (k.a ++ (k.B z.2.2.2.1 ++ k.H.word z.2.2.2.2))

def tail (w : Fin s) := k.a ++ (k.a ++ k.B w)

abbrev box := Mid.box k.ρ k.γ (Cylinder.coin s) k.outer k.inner k.G k.tail k.a

def middle (z : k.Z) := k.H.word z.1 ++ k.G z.2

def index (z : k.Z) := k.idx z.2

def pattern (V : X → List A) (m : ℕ) :
    Pattern A s X k.box.E k.Z (Word Q.q.R m) k.Public k.U where
  showPart z := (z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2.1,k.idx z.2.1,z.2.2)
  mid z := (z.1.2.2.2.2,z.2.1)
  idx := k.index
  read := by
    rintro ⟨⟨w,x,v,y,a⟩,b,z⟩ ⟨⟨w',x',v',y',a'⟩,b',z'⟩ h g
    simp only [Prod.mk.injEq] at h g
    exact Prod.ext (Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1
      (Prod.ext h.2.2.2.1 g.1)))) (Prod.ext g.2 h.2.2.2.2.2)
  reveal := by
    intro x y h
    exact congrArg (fun z : k.Public => z.2.2.2.2.1) h
  pre c := Scan.dial k.i k.y t h c.1
  link c := Oriented.link k.L k.T c.2.2.1
  j₁ c := c.2.1
  j₂ c := c.2.2.2.1
  j₃ c := c.2.2.2.2.2
  W := V
  M := k.middle
  V := Q.q.row

end Kit
end Port

end CutOverlaps.History.Sets

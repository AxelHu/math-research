import CutOverlaps.PlaceSelectMidTest

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Mid
open Shield Cells Decision DistinctPressure DistinctPressure.PacketGain

variable {M B N T v u w j e o J : ℕ} {C α θ ε : ℝ} {q : Pack A}
    {X Y Γ U : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype U]
    {κ : Measure X} (ρ : Measure Y) (γ : Measure Γ) (ν : Measure U)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    {a : Target φ I M n X} {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {r : ℂ} [Fintype A]

local notation "run" => RealMultipliers.word φ

variable [Nonempty X] [Nonempty Y] [Nonempty Γ] [Nonempty U]
    (P A₀ : Y → List A) (G : Γ → List A) (S : U → List A)
    (D₀ : List A)

/-- The third block and the old packet copies are retained by the
complete source but remain unconditioned in the middle trial. -/
def box : Box A where
  E := Y × Γ × U
  ν := ρ.prod (γ.prod ν)
  outer z := P z.1
  bridge z := A₀ z.1 ++ (G z.2.1 ++ S z.2.2)
  last := D₀

variable {W : Plan φ I M} (Q : Slotted W.S) (a : Target φ I M n X)
    (κ : Measure X) [IsProbabilityMeasure κ]

local notation "B₀" => box ρ γ ν P A₀ G S D₀
local notation "T₀" => Box.draw a Q B₀ κ m

def experiment (m : ℕ) : Cut (Box.draw a Q B₀ κ m) a κ ρ γ (ν.prod (Q.q.roll m)) where
  target z := z.2
  shown z := z.1.1.1
  gate z := z.1.1.2.1
  tail z := (z.1.1.2.2,z.1.2)
  front := P
  short := A₀
  door := G
  last z := S z.1 ++ (Q.q.row z.2 ++ D₀)
  spelling := by
    intro z
    change P z.1.1.1 ++ (a.word z.2 ++ ((A₀ z.1.1.1 ++ (G z.1.1.2.1 ++ S z.1.1.2.2)) ++
      (Q.q.row z.1.2 ++ D₀))) = _
    simp only [List.append_assoc]
  law := by
    have h := measurePreserving_prodAssoc ρ (γ.prod ν) (Q.q.roll m)
    have i := (MeasurePreserving.id ρ).prod (measurePreserving_prodAssoc γ ν (Q.q.roll m))
    have j : MeasurePreserving Prod.swap (((ρ.prod (γ.prod ν)).prod (Q.q.roll m)).prod κ)
        (κ.prod ((ρ.prod (γ.prod ν)).prod (Q.q.roll m))) := Measure.measurePreserving_swap
    have b := ((MeasurePreserving.id κ).prod (i.comp h)).comp j
    exact (measurePreserving_prodAssoc κ ρ (γ.prod (ν.prod (Q.q.roll m)))).symm.comp b

end Mid

end CutOverlaps.History.Sets

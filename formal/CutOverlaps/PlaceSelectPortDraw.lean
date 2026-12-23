import CutOverlaps.PlaceSelectPortKit

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Port
open Shield Cells Dictionary DistinctPressure.PacketGain
namespace Kit

variable {s j t h b E N J M : ℕ} [NeZero s] [NeZero j] (k : Kit A s j t h)
    {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {W : Plan φ I M} (Q : Slotted W.S) (u : Target φ I M n X)
    (κ : Measure X) [IsProbabilityMeasure κ]

local notation "T₀" => k.box.draw u Q κ m
local notation "X₀" => k.box.target (m := m) u Q κ
local notation "E₀" => k.box.outside (m := m) u Q κ
local notation "V₀" => k.box.copies (m := m) u Q κ

set_option maxHeartbeats 800000 in
def draw : Scan.Draw (T₀) k.i k.y t h where
  X := ((k.Start × k.Γ × Fin s) × Word Q.q.R m) × X
  μ := ((k.beginLaw.prod (k.γ.prod (Cylinder.coin s))).prod (Q.q.roll m)).prod κ
  rest x :=
    k.a ++ (k.B x.1.1.1.1 ++ (u.word x.2 ++
      (Oriented.link k.L k.T x.1.1.1.2.1 ++ (k.a ++ (k.B x.1.1.1.2.2.1 ++
        (k.H.word x.1.1.1.2.2.2 ++ (k.G x.1.1.2.1 ++
          (k.tail x.1.1.2.2 ++ (Q.q.row x.1.2 ++ k.a)))))))))
  build z x := ((((z,x.1.1.1),x.1.1.2),x.1.2),x.2)
  word := by
    intro z x
    change k.outer (z,x.1.1.1) ++ (u.word x.2 ++
      ((k.inner (z,x.1.1.1) ++ (k.G x.1.1.2.1 ++ k.tail x.1.1.2.2)) ++
        (Q.q.row x.1.2 ++ k.a))) = _
    simp only [outer,inner,List.append_assoc]
  law := by
    intro F
    change (∫ x, F x ∂(((Clock.dialLaw t h).prod k.beginLaw).prod
      (k.γ.prod (Cylinder.coin s)) |>.prod (Q.q.roll m) |>.prod κ)) = _
    rw [integral_prod _ Integrable.of_finite,integral_prod _ Integrable.of_finite,
      integral_prod _ Integrable.of_finite,integral_prod _ Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    conv_rhs =>
      rw [integral_prod _ Integrable.of_finite,integral_prod _ Integrable.of_finite,
        integral_prod _ Integrable.of_finite]

    rfl

end Kit
end Port

end CutOverlaps.History.Sets

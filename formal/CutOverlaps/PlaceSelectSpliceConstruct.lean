import CutOverlaps.PlaceSelectSpliceMeasured

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

variable {M L : ℕ} {W : Plan φ I M} (δ : Distortion.Data φ I)
    (a : Target φ I M n ↥(level F n)) (Q : Slotted W.S) (B : Box A) {w : List A} {c : ℝ}

local notation "run" => RealMultipliers.word φ


namespace Box

variable [Nonempty ↥(level F n)] [MeasurableSpace ↥(level F n)] [MeasurableSingletonClass ↥(level F n)]
    (κ : Measure ↥(level F n)) [IsProbabilityMeasure κ] (h : ∀ x, κ.real {x} = p.mass n x)


open Cells Defect

variable {u v : Type*} (new : B.E → u) (old : Word Q.q.R m → v)
    {J t : ℕ} {θ ζ C width η error : ℝ}
    (short : B.Short a Q m L) (enough : W.b*n ≤ m*Q.slots)

local notation "T" => B.draw a Q κ m
local notation "V₀" => B.copies (m := m) a Q κ
local notation "X₀" => B.target (m := m) a Q κ
local notation "Y" => symbol (new ∘ B.outside (m := m) a Q κ)
local notation "Z" => symbol (old ∘ V₀)
local notation "R₀" => symbol (a.tag t ∘ X₀)
local notation "ℒ" => PacketGain.base R₀ Y Z

theorem construct
    (count : m = (Q.stats p).copies W.b n)
    (anchor : ∀ x, a.word x = spelling F x ++ w)
    (budget : B.Budget φ I w (width + 7*θ*n*c + error - 3*toll δ))
    (data : Layout.Evidence p (B.layout a Q κ h short enough) (Q.stats p) m J t Y Z θ width η error)
    (test : Layout.Detects p (B.layout a Q κ h short enough) θ ζ C) :
    ∃ z : Stage p W Q L n J c θ ζ C, z.error = error := by
  subst m
  refine ⟨{
    q := B.draw a Q κ ((Q.stats p).copies W.b n)
    target := a
    draw := B.layout a Q κ h short enough
    full := B.complete a Q κ h short enough
    baseline := t
    newPart := symbol (new ∘ B.outside (m := (Q.stats p).copies W.b n) a Q κ)
    oldPart := symbol (old ∘ B.copies (m := (Q.stats p).copies W.b n) a Q κ)
    width := width
    eta := η
    error := error
    readings := data
    observed := test
    cost := ?_ },rfl⟩
  have pay := B.average p δ a Q κ h ((Q.stats p).copies W.b n) anchor budget
  exact pay.trans_eq (by ring)

end Box
end Shield

end CutOverlaps.History.Sets

import CutOverlaps.PlaceSelectSpliceAverage
import CutOverlaps.PlaceSelectSpliceDensity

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
local notation "first" => Layout.first n

theorem measurements
    (early : t ≤ depth (first / 8)) (err : 0 ≤ error) (wide : η * width ≤ θ * n)
    (income : ((dimH K).toReal - η) * width ≤ Dictionary.price B.ν new)
    (prior : m * Q.q.limit p ≤ Dictionary.price (Q.q.roll m) old + error)
    (posterior : Cells.entropy (T).paths univ ℒ ((T).gate p (first/2)) ≤ 3*θ*n + error)
    (middle : ∀ j < J, let h := Defect.resolution n j
      (1-θ) * Cells.entropy (T).paths univ (symbol (a.tag (depth (h/8)) ∘ X₀)) R₀ ≤
        cmi (T).paths (symbol X₀) ((ℒ).pair ((T).gate p (h/2))) R₀ + error) :
    Layout.Evidence p (B.layout a Q κ h short enough) (Q.stats p) m J t Y Z θ width η error := by
  refine ⟨early,B.key_reads a Q κ new old,B.independent a Q κ new old,err,wide,
    ?_,?_,posterior,middle⟩
  · rw [B.first_part]
    exact income
  rw [B.second_part]
  exact prior

end Box
end Shield

end CutOverlaps.History.Sets

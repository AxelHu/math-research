import CutOverlaps.PlaceSelectSpliceRecord
import CutOverlaps.PacketGainReuseLaw

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain Line

variable {M L : ℕ} {X : Type} [Fintype X]
    {W : Plan φ I M} (a : Target φ I M n X) (Q : Slotted W.S)

namespace Box

variable (B : Box A)

variable [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (κ : Measure X) [IsProbabilityMeasure κ]

local notation "T" => B.draw a Q κ m
local notation "G" => B.E × Word Q.T m
local notation "U" => Word W.S.A (m*Q.slots)
local notation "I₀" => B.key (m := m) a Q κ
local notation "X₀" => B.target (m := m) a Q κ

local notation "E₀" => B.outside (m := m) a Q κ
local notation "V₀" => B.copies (m := m) a Q κ
open Cells Dictionary

theorem joint : MeasurePreserving (fun y : (T).R => (E₀ y,V₀ y)) (T).ν
    (B.ν.prod (Q.q.roll m)) :=
  ⟨measurable_fst,Measure.fst_prod⟩

theorem read_outside : MeasurePreserving E₀ (T).ν B.ν :=
  (show MeasurePreserving Prod.fst (B.ν.prod (Q.q.roll m)) B.ν from
    ⟨measurable_fst,Measure.fst_prod⟩).comp (B.joint a Q κ)

theorem read_copies : MeasurePreserving V₀ (T).ν (Q.q.roll m) :=
  (show MeasurePreserving Prod.snd (B.ν.prod (Q.q.roll m)) (Q.q.roll m) from
    ⟨measurable_snd,Measure.snd_prod⟩).comp (B.joint a Q κ)

theorem read_target : MeasurePreserving X₀ (T).ν κ :=
  ⟨measurable_snd,Measure.snd_prod⟩

variable {J Y : Type*} (u : B.E → J) (v : Word Q.q.R m → Y)

theorem independent : Cells.Separate (T).paths (symbol (u ∘ E₀)) (symbol (v ∘ V₀)) :=
  independent_reads ((B.joint (m := m) a Q κ).comp (T).head_map) (label u) (label v)

theorem first_part : Cells.entropy (T).paths univ (symbol (u ∘ E₀)) (blank _) =
    Dictionary.price B.ν u := by
  rw [symbol_price]
  have h := B.read_outside (m := m) a Q κ
  have e := read_entropy h.measurable (T).ν (label u) (blank _)
  rw [h.map_eq] at e
  exact e

theorem second_part : Cells.entropy (T).paths univ (symbol (v ∘ V₀)) (blank _) =
    Dictionary.price (Q.q.roll m) v := by
  rw [symbol_price]
  have h := B.read_copies (m := m) a Q κ
  have e := read_entropy h.measurable (T).ν (label v) (blank _)
  rw [h.map_eq] at e
  exact e

theorem key_reads :
    (symbol I₀).refines ((symbol (u ∘ E₀)).pair (symbol (v ∘ V₀))) := by
  intro x y h
  have he : I₀ (y 0) = I₀ (x 0) := h
  have copy (w : (T).R) : Q.batch m ((I₀ w).1.2, (I₀ w).2) = V₀ w :=
    (Q.batch m).apply_symm_apply _
  refine ⟨congrArg (fun z : G × U => u z.1.1) he,?_⟩
  change v (V₀ (y 0)) = v (V₀ (x 0))
  rw [←copy,←copy (x 0),he]

end Box
end Shield

end CutOverlaps.History.Sets

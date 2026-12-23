import CutOverlaps.PlaceSelectPortIncome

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
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)

open Split

theorem cost_fee (U : List A) {x : ℂ} (hx : x ∈ I) : Shield.cost φ U x ≤ Split.fee d U := by
  refine (Split.upper d U hx).trans ?_
  rw [Split.charge,Split.fee,Split.tax]
  linarith only [Split.toll_nn d]

theorem cost_length (U : List A) {v : ℕ} (size : U.length ≤ v) :
    Split.fee d U ≤ d.P*(v:ℝ)+tax d :=
  add_le_add ((length_cost d U).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size) (Nat.cast_nonneg _))) le_rfl

theorem budget (p : k.Margins n) {B W₀ : ℕ} {c₀ c ε error : ℝ}
    (head : ∀ z, Split.fee d (k.H.word z) ≤ B*n+c₀)
    (gate : ∀ z, Split.fee d (k.G z) ≤ W₀*n+c)
    (small : (h:ℝ) ≤ ε*n) (δ : Distortion.Data φ I)
    (toll : 5*tax d + c₀ + c + 3*Shield.toll δ ≤ error) :
    k.box.Budget φ I k.a (((B+W₀:ℕ):ℝ)*n + 7*ε*n*(2*d.P) + error - 3*Shield.toll δ) := by
  rintro ⟨y,z,w⟩ x hx x₁ h₁ x₂ h₂ x₃ h₃
  change Shield.cost φ (k.outer y) x₃ + Shield.cost φ k.a x₂ +
    Shield.cost φ (k.inner y ++ (k.G z ++ k.tail w)) x₁ + Shield.cost φ k.a x ≤ _
  rw [inner_eq,Nat.cast_add]
  have a := (cost_fee d _ h₃).trans (cost_length d _ (p.outer y))
  have b := (cost_fee d _ h₂).trans (cost_length d _ p.guard)
  have e := (cost_fee d _ hx).trans (cost_length d _ p.guard)
  have mid := (cost_fee d _ h₁).trans ((fee_join d _ _).trans
    (add_le_add ((fee_join d _ _).trans
      (add_le_add (cost_length d _ (p.stem y)) (head y.2.2.2.2)))
      ((fee_join d _ _).trans
        (add_le_add (gate z) (cost_length d _ (p.tail w))))))
  push_cast at a mid
  have edge := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg d.P)
  linarith only [a,b,e,mid,toll,edge,mul_nonneg (Nat.cast_nonneg (α := ℝ) d.P)
    (Nat.cast_nonneg (α := ℝ) h)]

end Kit
end Port

end CutOverlaps.History.Sets

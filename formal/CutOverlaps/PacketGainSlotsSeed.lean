import CutOverlaps.PacketGainSlotsLaw

/-! A single inserted word gives an initial packet, for any
slot distribution on original products of the prescribed length. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace SlotLaw
open Line

variable (S : SlotLaw G)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval) (h : Invariant G K)

def seed : Source K :=
  wordSource G analytic h S.ν (fun _ => S.length) S.spell (fun _ => S.positive) 1 Nat.one_pos

def initial : Original G (S.seed analytic h) :=
  Original.realize G analytic h S.ν S.letter (fun _ => S.positive) 1 Nat.one_pos

def single : Template S (S.seed analytic h) (S.initial analytic h) where
  T := Unit
  build :=
    { toFun := fun z => z.2 (0 : Fin 1)
      invFun := fun a => ((),fun _ => a)
      left_inv := by
        rintro ⟨⟨⟩,v⟩
        change ((),fun _ : Fin 1 => v (0 : Fin 1)) = ((),v)
        congr 1
        funext i
        rw [Subsingleton.elim i (0 : Fin 1)]
      right_inv := fun _ => rfl }
  mass := fun _ => 1
  nonneg := fun _ => zero_le_one
  weight := by
    intro _ v
    change S.ν.real {v (0 : Fin 1)} = 1 * ∏ i : Fin 1, S.ν.real {v i}
    simp
  placed := fun _ => Placed.free

include analytic h in
theorem starts : Nonempty (Inventory G (S.Admits (K := K))) :=
  ⟨S.seed analytic h,S.initial analytic h,⟨S.single analytic h⟩⟩

end SlotLaw
end DistinctPressure.PacketGain

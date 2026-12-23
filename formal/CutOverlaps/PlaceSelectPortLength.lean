import CutOverlaps.PlaceSelectPortPublic

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Port
open Cells Dictionary DistinctPressure.PacketGain
variable {q : Pack A} {s b E H T N : ℕ} {B : Fin s → List A} {a : List A}
    {X Y J Z : Type}
local notation "run" => RealMultipliers.word φ
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)

open DistinctPressure

include d in
theorem slope_cost (U : List A) :
    -(Pressure.bits d.data.ρ) * U.length ≤ Split.loss φ I U := by
  letI : Nonempty A := ⟨i⟩
  apply Split.le_loss d
  intro x hx
  have high := d.data.derivative_upper U.length (MobiusOverlaps.Cuts.extend U.get)
    (d.base.sys.sub hx)
  rw [Shield.path_word] at high
  have low := Pressure.bits_le (d.large _ (d.base.sys.sub hx)) high
  rw [Pressure.bits_pow] at low
  rw [Shield.cost,bits,neg_div,neg_mul,mul_comm]
  exact neg_le_neg low

include d in
theorem bounded (c : ℝ) :
    ∃ b : ℕ, ∀ (n : ℕ) (U : List A), Split.fee d U ≤ c*n → U.length ≤ b*n := by
  have pos : 0 < -(Pressure.bits d.data.ρ) := by
    rw [Pressure.bits,neg_pos]
    exact div_neg_of_neg_of_pos (Real.log_neg d.data.small.1 d.data.small.2) Pressure.log_two_pos
  obtain ⟨b,room⟩ := exists_nat_gt (c / -(Pressure.bits d.data.ρ))
  rw [div_lt_iff₀ pos,mul_comm] at room
  refine ⟨b,?_⟩
  intro n U cost
  have high := (slope_cost d U).trans ((le_add_of_nonneg_right (Split.tax_nn d)).trans cost)
  have low := high.trans (mul_le_mul_of_nonneg_right room.le (Nat.cast_nonneg n))
  rw [mul_assoc] at low
  exact_mod_cast le_of_mul_le_mul_left low pos

end Port

end CutOverlaps.History.Sets

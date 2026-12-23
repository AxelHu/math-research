import CutOverlaps.PlaceSelectPortActs
import CutOverlaps.PlaceSelectPortDraw
import CutOverlaps.PlaceSelectPortCut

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

open Cylinder (count_prod count_positive)

def fixed (s j : ℕ) (u : ℝ) :=
  Cylinder.count (Fin s) + (Cylinder.count (Selector j) +
    (Cylinder.count (Fin s) + (u + Cylinder.count (Fin s))))

omit [NeZero s] [NeZero j] in
theorem dial (t₀ : t ≤ n) (h₀ : h ≤ n) :
    Cylinder.count (Clock.Dial t h) ≤ Disks.feeStamp n := by
  have h : Cylinder.count (Clock.Dial t h) ≤ Cylinder.count (Clock.Dial n n) := by
    apply count_le
    simp only [Clock.Dial,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.succ_le_succ t₀) (Nat.succ_le_succ h₀)
  refine h.trans ?_
  rw [count_prod (Fin (n+1)) (Fin (n+1))]
  simp only [Cylinder.count,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
    Disks.feeStamp,←add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  linarith only [Real.log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)]

theorem public_small {α : ℝ} (cheap : fixed s j (Cylinder.count k.U) ≤ α/16*n)
    (stamp : Disks.feeStamp n ≤ α/16*n) (t₀ : t ≤ n) (h₀ : h ≤ n) :
    Cylinder.count k.Public ≤ α/8*n := by
  rw [count_prod (Clock.Dial t h) (Fin s × Selector j × Fin s × k.U × Fin s),
    count_prod (Fin s) (Selector j × Fin s × k.U × Fin s),count_prod (Selector j) (Fin s × k.U × Fin s),
    count_prod (Fin s) (k.U × Fin s),count_prod k.U (Fin s)]
  unfold fixed at cheap
  linarith only [cheap,stamp,dial t₀ h₀]

omit [NeZero s] [NeZero j] in
theorem cheap {α : ℝ} (pos : 0 < α) (s j : ℕ) (u : ℝ) :
    ∀ᶠ n : ℕ in atTop, fixed s j u ≤ α/16*n ∧ Disks.feeStamp n ≤ α/16*n ∧ u ≤ n := by
  filter_upwards [Disks.stamp_small (show 0 < α/16 by positivity),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop u),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (fixed s j u / (α/16)))] with n stamp big h
  rw [div_le_iff₀ (by positivity : 0 < α/16),mul_comm] at h
  exact ⟨h,stamp,big⟩

end Kit
end Port

end CutOverlaps.History.Sets

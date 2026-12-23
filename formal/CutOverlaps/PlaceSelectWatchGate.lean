import CutOverlaps.PlaceSelectWatchCouple
import CutOverlaps.PacketGainMidBudget

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open Cells DistinctPressure DistinctPressure.PacketGain

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    {Γ : Type*} [MeasurableSpace Γ] {label : Cells Γ}
    {T N : ℕ} {C : ℝ}

local notation "run" => RealMultipliers.word φ

include d in
theorem modulus (U : List A) {x : ℂ} (hx : x ∈ I) :
    tolerance (Shield.cost φ U x) = ‖deriv (run U) x‖ := by
  rw [tolerance,Shield.cost,bits,neg_div,neg_neg]
  exact pow_bits (d.large _ (d.base.sys.sub hx))

theorem scale (U : List A) (high : 2*d.data.maximum ≤ C) (x : ℂ) (hx : x ∈ I) :
    Probe.comparable C ‖deriv (run U) x‖ (period ⌈Shield.cost φ U 0⌉₊) := by
  have live := d.data.large
  have nn := bits_nonneg (norm_nonneg _) (d.slope U (d.base.sys.sub d.origin)).2
  have cmp := d.derivatives U (d.base.sys.sub d.origin) (d.base.sys.sub hx)
  let t := Shield.cost φ U 0
  have lo := tolerance_anti (Nat.ceil_lt_add_one (show 0 ≤ t from nn)).le
  have hi := tolerance_anti (Nat.le_ceil t)
  have eq : tolerance (t+1) = tolerance t/2 := by
    rw [tolerance,tolerance,neg_add,Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_neg_one,div_eq_mul_inv]
  rw [eq,modulus d U d.origin] at lo
  rw [modulus d U d.origin] at hi
  constructor
  · refine cmp.upper.trans ?_
    calc
      _ ≤ d.data.maximum*(2*tolerance ↑⌈t⌉₊) :=
        mul_le_mul_of_nonneg_left (by linarith only [lo]) (zero_le_one.trans live)
      _ = 2*d.data.maximum*tolerance ↑⌈t⌉₊ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right high (tolerance_pos _).le
  exact hi.trans (cmp.lower.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

def make (U : Γ → List A) (high : 2*d.data.maximum ≤ C)
    (short : ∀ g, Shield.cost φ (U g) 0 ≤ T)
    (near : ∀ g h, h ∈ label.atPoint g → ∀ y ∈ I, dist (run (U g) y) (run (U h) y) ≤ period N) :
    Gate φ I label N T C where
  word := U
  level g := ⌈Shield.cost φ (U g) 0⌉₊
  high g := Nat.ceil_le.mpr (short g)
  scale g := scale d (U g) high
  near := near

end Lens

end CutOverlaps.History.Sets

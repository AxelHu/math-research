import CutOverlaps.PacketGainGrid
import CutOverlaps.SlicePotential

/-! A fresh block and its entire coded continuation are jointly
independent of the earlier records. Conditioning by the earlier
records thus leaves their mutual information unchanged. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν]

def Ahead (F : Cells (Path A)) : Prop :=
  ∀ x y : Path A, (∀ i, 0 ≤ i → x i = y i) → y ∈ F.atPoint x

theorem ahead_words (j : ℕ) : Ahead (words A j) := by
  intro x y eq
  exact funext fun i : Fin j => (eq ((0:ℕ) + (i.val:ℤ)) (by omega)).symm

omit [MeasurableSingletonClass A] [Fintype A] in
theorem Ahead.pair {X Y : Cells (Path A)} (fx : Ahead X) (fy : Ahead Y) :
    Ahead (X.pair Y) :=
  fun x y eq => ⟨fx x y eq,fy x y eq⟩

theorem fresh {F : Cells (Path A)} (future : Ahead F) (n : ℕ) :
    Separate (independent ν) (words A n) (Grid.moved F n) := by
  intro x
  let U := (words A n).atPoint x
  let V := (Grid.moved F n).atPoint x
  have pre : splice n ⁻¹' (V ∩ U) = U ×ˢ V := by
    ext z
    have first : block 0 n (splice n z) = block 0 n z.1 := by
      funext i
      have lt : (i.val : ℤ) < n := by exact_mod_cast i.isLt
      simp only [block,Nat.cast_zero,zero_add,splice,if_pos lt]
    have tail : F.atPoint (shift n (splice n z)) = F.atPoint (shift n z.2) := by
      apply F.stable
      apply future
      intro i hi
      simp only [shift,splice,if_neg (show ¬ i + (n:ℤ) < n by omega)]
    change (shift n (splice n z) ∈ F.atPoint (shift n x) ∧
      block 0 n (splice n z) = block 0 n x) ↔ (block 0 n z.1 = block 0 n x ∧
      shift n z.2 ∈ F.atPoint (shift n x))
    rw [first,and_comm]
    apply and_congr_right
    intro _
    constructor
    · intro h
      rw [← F.stable h,tail]
      exact F.mem _
    · intro h
      rw [← F.stable h,← tail]
      exact F.mem _
  have mp : MeasurePreserving (splice n) ((independent ν).prod (independent ν))
      (independent ν) := ⟨measurable_splice _,independent_splice ν _⟩
  have meas : MeasurableSet (V ∩ U) :=
    ((Grid.moved F n).meas x).inter ((words A n).meas x)
  change (independent ν).real (V ∩ U) = (independent ν).real V * (independent ν).real U
  rw [← mp.measureReal_preimage meas.nullMeasurableSet,pre,measureReal_prod_prod,mul_comm]

variable [Nonempty A] {f : A → ℝ → ℝ} (r : Components.Realized f segment Unit)

theorem ahead_location (v : ℕ) : Ahead (location r v) := by
  intro x y eq
  have same := r.observation.reads_future r.observation.on_core x y eq
  change (seen r).value y ∈ (grid r.core v).atPoint ((seen r).value x)
  rw [show (seen r).value x = (seen r).value y from same]
  exact (grid r.core v).mem _

end DistinctPressure.PacketGain

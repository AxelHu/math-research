import CutOverlaps.PlaceSelectPulseChoices
import CutOverlaps.PlaceSelectPulseScale

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

open DistinctPressure

theorem pool {Y : Type*} [Fintype Y] {t : ℝ}
    (w : Y → List A) (short : ∀ y, 1 ≤ (w y).length ∧ (w y).length ≤ m)
    (many : (m+1:ℝ) * (2:ℝ)^t ≤ Fintype.card Y) :
    ∃ (n : ℕ) (S : Finset Y), 1 ≤ n ∧ S.Nonempty ∧ t ≤ Cylinder.count S ∧
      ∃ W : S → Word A n, ∀ y, List.ofFn (W y) = w y := by
  let T := Finset.range (m+1)
  let select := fun n => Finset.univ.filter fun y => (w y).length = n
  have within : ∀ y ∈ Finset.univ, (w y).length ∈ T :=
    fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (short y).2)
  have total : ∑ i ∈ T, (2:ℝ)^t ≤ ∑ i ∈ T, ∑ _ ∈ select i, (1:ℝ) := by
    unfold select
    rw [Finset.sum_fiberwise_of_maps_to within]
    simpa [T,nsmul_eq_mul] using many
  obtain ⟨n,_,hn⟩ := Finset.exists_le_of_sum_le (show T.Nonempty from
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩) total
  have size : (2:ℝ)^t ≤ ((select n).card:ℝ) := by simpa using hn
  have live : (select n).Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) size))
  have lengths (y : select n) : (w y).length = n := (Finset.mem_filter.mp y.property).2
  obtain ⟨y,hy⟩ := live
  refine ⟨n,select n,(short y).1.trans_eq (lengths ⟨y,hy⟩),⟨y,hy⟩,?_,?_⟩
  · have h := Pressure.bits_le (by positivity) size
    rw [Pressure.bits_two_rpow] at h
    rw [Cylinder.count,Fintype.card_coe]
    exact h
  have words : ∀ y : select n, ∃ u : Word A n, List.ofFn u = w y := by
    intro z
    generalize e : w z = u
    have len : u.length = n := e ▸ lengths z
    exact (show ∃ f : Word A u.length, List.ofFn f = u from ⟨u.get,u.ofFn_get⟩) |>.elim
      fun h eq => ⟨fun i => h (Fin.cast len.symm i),by simpa [len] using eq⟩
  exact Classical.skolem.mp words

end Pulse
end Variation

end CutOverlaps.History.Sets

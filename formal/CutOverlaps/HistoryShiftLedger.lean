import CutOverlaps.HistoryShift
import CutOverlaps.TerminalDepth

/-! The uniform shift through J levels telescopes to F increments
of length J. Sum only the positive part of their deficits. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Shift
open Cells Phase
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {N J F c m n u v : ℕ} {δ ε : ℝ}
    {X Y W : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (τ : Measure W) [IsProbabilityMeasure τ]

theorem slide (h : ℕ → ℝ) (F : ℕ) (le : J ≤ m) :
    (∑ j : Fin J, (h (m+F-j.val) - h (m-j.val))) =
      ∑ i ∈ Finset.range F, (h (m+1-J+i+J) - h (m+1-J+i)) := by
  let a := m+1-J
  rw [Fin.sum_univ_eq_sum_range (fun j => h (m+F-j) - h (m-j)) J,
    ←Finset.sum_range_reflect]
  have e : (∑ j ∈ Finset.range J, (h (m+F-(J-1-j)) - h (m-(J-1-j)))) =
      ∑ j ∈ Finset.range J, (h (a+(j+F)) - h (a+j)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 2 <;> unfold a <;> omega
  rw [e,Dictionary.Ledger.slide (fun j => h (a+j)) F J]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show a+(J+i) = m+1-J+i+J by unfold a; omega]

def loss (ρ : Measure unitInterval) (J F : ℕ) (δ : ℝ) (m : ℕ) :=
  ∑ i ∈ Finset.range F, Profile.gap ρ J δ (m+1-J+i)

theorem low (ρ : Measure unitInterval) (F : ℕ) (δ : ℝ) (le : J ≤ m) :
    F*(δ*J) ≤
      (∑ j : Fin J, (Tail.level ρ (m+F-j.val) - Tail.level ρ (m-j.val))) +
        loss ρ J F δ m := by
  rw [slide _ _ le,loss,←Finset.sum_add_distrib]
  refine le_trans (le_of_eq (by simp : (F:ℝ)*(δ*J) =
    ∑ _ ∈ Finset.range F, δ*J)) ?_
  exact Finset.sum_le_sum fun i _ => sub_le_iff_le_add'.mp (le_max_right _ _)

def inside (N J F : ℕ) := Finset.Ico J (N+1-F)

theorem loss_bound (ρ : Measure unitInterval) (N J F : ℕ) (δ : ℝ) (pos : 0 < J) :
    (∑ m ∈ inside N J F, loss ρ J F δ m) ≤ F * Profile.deficit ρ N J δ := by
  unfold loss
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => Profile.deficit ρ N J δ) ?_).trans_eq (by simp)
  intro i hi
  have hi := Finset.mem_range.mp hi
  let f := fun m => m+1-J+i
  have inj : Set.InjOn f ↑(inside N J F) := by
    intro x hx y hy eq
    have := (Finset.mem_Ico.mp hx).1
    have := (Finset.mem_Ico.mp hy).1
    unfold f at eq
    omega
  have sub : (inside N J F).image f ⊆ Finset.range N := by
    intro z hz
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp hm
    apply Finset.mem_range.mpr
    unfold f
    omega
  change _ ≤ ∑ i ∈ Finset.range N, Profile.gap ρ J δ i
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => Profile.zero_le_gap _ _ _ _))
  rw [Finset.sum_image inj]

end CutOverlaps.History.Shift

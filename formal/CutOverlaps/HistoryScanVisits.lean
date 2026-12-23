import CutOverlaps.HistoryScanCalendar
import CutOverlaps.ClockPacketCrossings

/-! Choose a first crossing strictly before the midpoint.
Thus increasing only the first clock cannot wrap around. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Clock (Dial dialLaw)
open Frame (mark clock)
variable {q : Pack A} {b : A} {s h N : ℕ}

namespace Draw
open Clock (half crossing crossing_count)
variable {u c H J R : ℕ} {η : ℝ}

theorem before (Y : Fin (h+1) → ℝ) (H : ℕ)
    (step : ∀ i j : Fin (h+1), j.val ≤ h/2 → j.val = i.val+1 → Y j ≤ Y i + H)
    {x : ℝ} (lo : Y 0 ≤ x) (hi : x < Y (half h)) :
    ∃ i : Fin (h+1), i.val < h/2 ∧ Y i ≤ x ∧ x ≤ Y i + H := by
  let F := fun i : Fin (h+1) => if i.val ≤ h/2 then Y i else Y (half h)
  have jump (i j : Fin (h+1)) (t : j.val ≤ h/2) (s : j.val = i.val+1) :
      F j ≤ F i + H := by
    rw [show F j = Y j from if_pos t,
        show F i = Y i from if_pos (by omega : i.val ≤ h/2)]
    exact step i j t s
  have first : F 0 ≤ x := by simpa [F] using lo
  have last : x ≤ F (half h) := by simpa [F] using hi.le
  obtain ⟨i,l,r⟩ := Clock.between_ticks F H jump first last
  have small : i.val < h/2 := by
    by_contra! le
    have eq : F i = Y (half h) := by
      unfold F
      split
      · exact congrArg Y (Fin.ext (le_antisymm (by assumption) le))
      rfl
    exact hi.not_ge (eq ▸ l)
  rw [show F i = Y i from if_pos small.le] at l r
  exact ⟨i,small,l,r⟩

theorem visit (freq : Frequent q φ D R n η) (Y : Fin (h+1) → ℝ)
    (step : ∀ i j : Fin (h+1), j.val ≤ h/2 → j.val = i.val+1 → Y j ≤ Y i + H)
    (end' : Y 0 + R*n + 1 ≤ Y (half h)) (room : Y 0 + R*n + c + J + 1 ≤ u)
    (T : Set (Fin (h+1)))
    (keep : ∀ i j, i.val < h/2 → J ≤ j → Good q φ D η j → crossing c H u j (Y i) → i ∈ T) :
    η*n ≤ (Finset.univ.filter fun i => i ∈ T).card * ((H:ℝ)+1) := by
  let x := (u:ℝ)-Y 0-R*n-c
  let l := ⌊x⌋₊
  have pos : 0 ≤ x := by unfold x; linarith only [room,Nat.cast_nonneg (α := ℝ) J]
  have le : (l:ℝ) ≤ x := Nat.floor_le pos
  have right : x < (l:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨S,card,all⟩ := freq l
  refine card.trans ?_
  have high : S.card ≤ (Finset.univ.filter (fun i => i ∈ T)).card*(H+1) := by
    apply crossing_count (c := c) (v := u) _ _ Y
    intro j hj
    obtain ⟨lo,hi,good⟩ := all j hj
    have a := Nat.cast_le (α := ℝ) |>.mpr lo
    have z := Nat.cast_le (α := ℝ) |>.mpr hi
    rw [Nat.cast_add,Nat.cast_mul] at z
    unfold x at right le
    have jc : (J:ℝ) ≤ j := by linarith only [room,right,a]
    obtain ⟨i,inside,p,r⟩ := before Y H step (x := (u:ℝ)-j-c)
      (by linarith only [le,z]) (by linarith only [right,a,end'])
    have ok : crossing c H u j (Y i) := ⟨by linarith only [p],by linarith only [r]⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,keep i j inside (by exact_mod_cast jc) good ok⟩,ok⟩
  exact_mod_cast high


end Draw

end CutOverlaps.History.Sets.Scan

import CutOverlaps.ClockPacketCross

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components
open scoped Classical
variable {h c R v b n : ℕ}

theorem crossing_count (S : Finset ℕ) (T : Finset (Fin (h+1))) (Y : Fin (h+1) → ℝ)
    (hit : ∀ j ∈ S, ∃ i ∈ T, crossing c R v j (Y i)) :
    S.card ≤ T.card*(R+1) := by
  let rows := fun i => S.filter fun j => crossing c R v j (Y i)
  have sub : S ⊆ T.biUnion rows := by
    intro j hj
    obtain ⟨i,hi,x⟩ := hit j hj
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hj,x⟩⟩
  have each (i) : (rows i).card ≤ R+1 := by
    by_cases live : (rows i).Nonempty
    · let a := (rows i).min' live
      have ha := (Finset.mem_filter.mp ((rows i).min'_mem live)).2
      have cap : rows i ⊆ Finset.Icc a (a+R) := by
        intro j hj
        have e := (Finset.mem_filter.mp hj).2
        have b : (j:ℝ) ≤ a+R := by linarith only [e.1,ha.2]
        exact Finset.mem_Icc.mpr ⟨(rows i).min'_le j hj,by exact_mod_cast b⟩
      exact (Finset.card_le_card cap).trans (by rw [Nat.card_Icc]; omega)
    simp [Finset.not_nonempty_iff_eq_empty.mp live]
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (fun i _ => each i)).trans (by simp)))

variable {K : Set unitInterval} {q : Source K} {η : ℝ}

theorem visit (freq : Frequent q b n η) (Y : Fin (h+1) → ℝ)
    (step : ∀ i j : Fin (h+1), j.val ≤ h/2 → j.val = i.val+1 → Y j ≤ Y i + R)
    (end' : Y 0 + b*n + 1 ≤ Y (half h)) (room : Y 0 + b*n + 2*c + 1 ≤ v)
    (T : Set (Fin (h+1)))
    (keep : ∀ i j, c ≤ j → Good q η j → crossing c R v j (Y i) → i ∈ T) :
    η*n ≤ (Finset.univ.filter fun i => i ∈ T).card * ((R:ℝ)+1) := by
  let x := (v:ℝ)-Y 0-b*n-c
  let l := ⌊x⌋₊
  have pos : 0 ≤ x := by unfold x; linarith only [room,Nat.cast_nonneg (α := ℝ) c]
  have le : (l:ℝ) ≤ x := Nat.floor_le pos
  have right : x < (l:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨S,card,all⟩ := freq l
  refine card.trans ?_
  have high : S.card ≤ (Finset.univ.filter (fun i => i ∈ T)).card*(R+1) := by
    apply crossing_count (c := c) (v := v) _ _ Y
    intro j hj
    obtain ⟨lo,hi,good⟩ := all j hj
    have a := Nat.cast_le (α := ℝ) |>.mpr lo
    have z := Nat.cast_le (α := ℝ) |>.mpr hi
    rw [Nat.cast_add,Nat.cast_mul] at z
    unfold x at right le
    have jc : (c:ℝ) ≤ j := by linarith only [room,right,a]
    obtain ⟨i,p,r⟩ := between_ticks Y R step (x := (v:ℝ)-j-c)
      (by linarith only [le,z]) (by linarith only [right,a,end'])
    have ok : crossing c R v j (Y i) := ⟨by linarith only [p],by linarith only [r]⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,keep i j (by exact_mod_cast jc) good ok⟩,ok⟩
  exact_mod_cast high

end DistinctPressure.PacketGain.Clock

import MultiplicativeConvolutions.OrderedSparseRepresentatives
import MultiplicativeConvolutions.CalendarBlocksLaw
import MultiplicativeConvolutions.BernoulliPrefixLaw

/-! The empty-group bound is evaluated on the original one-sided IID
address, with actual consecutive nonoverlapping blocks of length m. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCalendarEmptyGroups
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.SparseCalendarGroups
open MultiplicativeConvolutions.OrderedSparseRepresentatives
open MultiplicativeConvolutions.CalendarBlocksLaw
open MultiplicativeConvolutions.EmptyGroupConcentration
open MultiplicativeConvolutions.BernoulliPrefixLaw

theorem contiguous_slot_injective {N m : ℕ} :
    Function.Injective (fun p : Fin N×Fin m=>p.1.1*m+p.2.1) := by
  intro x y h
  change x.1.1*m+x.2.1=y.1.1*m+y.2.1 at h
  have hx := x.2.2
  have hy := y.2.2
  have H : x.1.1=y.1.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have t := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at t
      exact (by omega : False)
    · have t := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at t
      exact (by omega : False)
  have HK : x.2.1=y.2.1 := by rw [H] at h; omega
  exact Prod.ext (Fin.ext H) (Fin.ext HK)

variable {r : ℕ}

theorem empty_marker_count_original {active : Set (Fin r)} (m N : ℕ) (x : ℕ→Fin r) :
    markerCount (fun g : Fin N=>emptyMarker activeᶜ m (fun j=>x (g.1*m+j.1))) =
      ((emptyGroups (fun i=>x i∈active) m N).card:ℝ) := by
  classical
  let B := emptyGroups (fun i=>x i∈active) m N
  have H (g : Fin N) : ((fun j : Fin m=>x (g.1*m+j.1)) ∈ emptyGroup activeᶜ m) ↔ g∈B := by
    simp only [emptyGroup,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_compl_iff,
      B,emptyGroups,groupNonempty,Finset.mem_filter,Finset.mem_univ,true_and,not_exists,not_and]
    exact ⟨fun h k hk=>h ⟨k,hk⟩,fun h k=>h k.1 k.2⟩
  have E (g : Fin N) :
      mark (emptyMarker activeᶜ m (fun j=>x (g.1*m+j.1)))=(if g∈B then 1 else 0) := by
    by_cases h : g∈B
    · rw [if_pos h,emptyMarker,if_pos ((H g).mpr h)]
      simp [mark]
    · rw [if_neg h,emptyMarker,if_neg (fun E=>h ((H g).mp E))]
      simp [mark]
  unfold markerCount
  simp only [E]
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp [B]

theorem original_calendar_empty_bound (μ : Measure (Fin r)) [IsProbabilityMeasure μ]
    (active : Set (Fin r)) (m N : ℕ) {κ : ℝ}
    (hκ : (μ.real activeᶜ)^m*(Real.exp 1-1)≤κ/2) :
    (law μ).real {x | κ*(N:ℝ)≤((emptyGroups (fun i=>x i∈active) m N).card:ℝ)}≤
      Real.exp (-(κ*(N:ℝ))/2) := by
  let H (x : ℕ→Fin r) (g : Fin N) (j : Fin m) := x (g.1*m+j.1)
  have hMeas : Measurable H := measurable_pi_lambda _ fun _=>
    measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have hMap : (law μ).map H=Measure.pi (fun _ : Fin N=>Measure.pi (fun _ : Fin m=>μ)) :=
    iid_blocks_of_disjoint_slots μ (fun p : Fin N×Fin m=>p.1.1*m+p.2.1) contiguous_slot_injective
  have hC := independent_empty_groups_exponential (I:=Fin N) μ activeᶜ
    (Set.to_countable _).measurableSet m hκ
  simp only [Fintype.card_fin] at hC
  have hmSet : MeasurableSet {x : Fin N→Fin m→Fin r |
    κ*(N:ℝ)≤markerCount (fun i=>emptyMarker activeᶜ m (x i))} :=
    (measurable_of_countable (fun x : Fin N→Fin m→Fin r=>
      markerCount (fun i=>emptyMarker activeᶜ m (x i)))) measurableSet_Ici
  rw [←hMap,measureReal_def,Measure.map_apply hMeas hmSet] at hC
  simp only [Set.preimage_setOf_eq, H,empty_marker_count_original] at hC
  exact hC

end MultiplicativeConvolutions.OriginalCalendarEmptyGroups

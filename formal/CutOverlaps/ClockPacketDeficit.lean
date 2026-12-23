import CutOverlaps.ClockPacketTerminal

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components
open scoped Classical

variable {K : Set unitInterval} (q : Source K)

def responseAt (L k : ℕ) :=
  Step.contrast (sampleLaw q L) (fun x => digit L 0 (samplePoint q L x)) (2^k)

theorem local_deficit (u v : ℕ) :
    (v - (pointPrice q (u+v) - pointPrice q u)) * Real.log 2 - 3 ≤
      ∑ k ∈ Finset.range v, responseAt q (u+v) k := by
  have h := local_telescope (sampleLaw q (u+v)) (samplePoint q (u+v)) u v
  dsimp only at h
  rw [sample_price q (u+v) le_rfl,sample_price q (u+v) (Nat.le_add_right _ _)] at h
  exact h

def levels (u v t : ℕ) (η : ℝ) :=
  (Finset.range v).filter fun k => t ≤ k ∧ η ≤ responseAt q (u+v) k

theorem level_count (u v t : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (v - (pointPrice q (u+v) - pointPrice q u)) * Real.log 2 - 3 ≤
      v*η + t + (levels q u v t η).card := by
  let T := levels q u v t η
  let D := Finset.range v ∩ Finset.range t
  have cost (S : Finset ℕ) (hS : S ⊆ Finset.range v) :
      (∑ k ∈ Finset.range v, if k ∈ S then (1:ℝ) else 0) = S.card := by
    rw [← Finset.sum_filter]
    have eq : (Finset.range v).filter (· ∈ S) = S := by
      ext k
      exact Finset.mem_filter.trans ⟨And.right,fun hk => ⟨hS hk,hk⟩⟩
    simp [eq]
  have cap : ∑ k ∈ Finset.range v, responseAt q (u+v) k ≤
      ∑ k ∈ Finset.range v, (η+(if k ∈ D then (1:ℝ) else 0)+(if k ∈ T then (1:ℝ) else 0)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have h : responseAt q (u+v) k ≤ 1 := Step.contrast_le _ _ (by positivity)
    by_cases early : k < t
    · rw [if_pos (show k ∈ D from Finset.mem_inter.mpr ⟨hk,Finset.mem_range.mpr early⟩)]
      split <;> linarith
    rw [if_neg (show k ∉ D from fun h => early (Finset.mem_range.mp (Finset.mem_inter.mp h).2))]
    by_cases good : η ≤ responseAt q (u+v) k
    · rw [if_pos (show k ∈ T from Finset.mem_filter.mpr ⟨hk,not_lt.mp early,good⟩)]
      linarith
    split <;> linarith
  refine (local_deficit q u v).trans (cap.trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,cost D Finset.inter_subset_left,
    cost T (Finset.filter_subset _ _),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have ht : D.card ≤ t :=
    (Finset.card_le_card (show D ⊆ Finset.range t from Finset.inter_subset_right)).trans_eq
      (Finset.card_range _)
  exact add_le_add (add_le_add le_rfl (Nat.cast_le.mpr ht)) le_rfl

end DistinctPressure.PacketGain.Clock

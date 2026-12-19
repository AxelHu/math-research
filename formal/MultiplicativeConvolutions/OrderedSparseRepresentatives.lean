import MultiplicativeConvolutions.SparseCalendarGroups

/-! Actual group representatives with deterministic endpoints. The
first group may be sacrificed as a rounding placeholder so the list
is strictly ordered even if the original first active slot is zero.
At most two endpoints are then added to the empty-group count. -/
noncomputable section
namespace MultiplicativeConvolutions.OrderedSparseRepresentatives
open Set Finset
open MultiplicativeConvolutions.SparseCalendarGroups

def groupNonempty (active : ℕ→Prop) (m g : ℕ) : Prop :=
  ∃ j<m, active (g*m+j)

def orderedRep (active : ℕ→Prop) (m N : ℕ) (j : Fin (N+1)) : ℕ :=
  if j.1=0 then 0 else if j.1<N then representative active m j.1 else N*m

theorem orderedRep_bounds (active : ℕ→Prop) {m N : ℕ} (hm : 0<m) (j : Fin (N+1)) :
    j.1*m≤orderedRep active m N j ∧ orderedRep active m N j<(j.1+1)*m := by
  by_cases h0 : j.1=0
  · simp [orderedRep,h0,hm]
  · by_cases hN : j.1<N
    · rw [orderedRep,if_neg h0,if_pos hN,representative,Nat.add_mul,one_mul]
      have hOff := offset_lt active hm j.1
      omega
    · have H : j.1=N := Nat.le_antisymm (Nat.le_of_lt_succ j.2) (Nat.le_of_not_gt hN)
      rw [orderedRep,if_neg h0,if_neg hN,H,Nat.add_mul,one_mul]
      omega

theorem orderedRep_strict (active : ℕ→Prop) {m N : ℕ} (hm : 0<m) :
    StrictMono (orderedRep active m N) := by
  intro i j hij
  have hBound := (orderedRep_bounds active hm i).2
  have H : (i.1+1)*m≤j.1*m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hij)
  exact hBound.trans_le (H.trans (orderedRep_bounds active hm j).1)

theorem orderedRep_gap (active : ℕ→Prop) {m N : ℕ} (hm : 0<m) (j : Fin N) :
    orderedRep active m N j.succ-orderedRep active m N j.castSucc≤2*m := by
  have H1 := (orderedRep_bounds active hm j.succ).2
  have H0 := (orderedRep_bounds active hm j.castSucc).1
  change orderedRep active m N j.succ < (j.1+1+1)*m at H1
  change j.1*m≤orderedRep active m N j.castSucc at H0
  simp only [Nat.add_mul,one_mul] at H1
  omega

theorem orderedRep_start (active : ℕ→Prop) (m N : ℕ) :
    orderedRep active m N 0=0 := by simp [orderedRep]

theorem orderedRep_end (active : ℕ→Prop) (m N : ℕ) :
    orderedRep active m N (Fin.last N)=N*m := by
  by_cases h : N=0 <;> simp [orderedRep,h]

def useGroups (active : ℕ→Prop) (m N : ℕ) : Finset (Fin (N+1)) := by
  classical
  exact Finset.univ.filter (fun j=>0<j.1 ∧ j.1<N ∧ groupNonempty active m j.1)

def emptyGroups (active : ℕ→Prop) (m N : ℕ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j=>¬groupNonempty active m j.1)

theorem selected_representative_active (active : ℕ→Prop) (m N : ℕ) {j : Fin (N+1)}
    (hj : j∈useGroups active m N) : active (orderedRep active m N j) := by
  classical
  obtain ⟨h0,hN,hA⟩ := (Finset.mem_filter.mp hj).2
  rw [orderedRep,if_neg h0.ne',if_pos hN]
  exact representative_active active m j.1 hA

theorem count_nonselected (active : ℕ→Prop) (m N : ℕ) :
    (useGroups active m N)ᶜ.card≤(emptyGroups active m N).card+2 := by
  classical
  let E := emptyGroups active m N
  let B : Finset (Fin (N+1)) := {0,Fin.last N}
  have hSub : (useGroups active m N)ᶜ⊆E.image Fin.castSucc ∪ B := by
    intro j hj
    have hNot := Finset.mem_compl.mp hj
    by_cases h0 : j.1=0
    · exact Finset.mem_union_right _ (by have H : j=0 := Fin.ext h0; simp [B,H])
    by_cases hN : j.1=N
    · exact Finset.mem_union_right _ (by have H : j=Fin.last N := Fin.ext hN; simp [B,H])
    have hjN : j.1<N := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) hN
    have hE : ¬groupNonempty active m j.1 := by
      intro h
      exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero h0,hjN,h⟩)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨⟨j.1,hjN⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hE⟩,Fin.ext rfl⟩)
  have HB : B.card≤2 := (Finset.card_insert_le _ _).trans (by simp)
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
    (add_le_add Finset.card_image_le HB))

end MultiplicativeConvolutions.OrderedSparseRepresentatives

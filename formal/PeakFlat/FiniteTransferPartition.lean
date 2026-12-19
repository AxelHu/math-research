import PeakFlat.FiniteTransferResidual

/-! Exact factorization of a finite prefix into consecutive transfer
blocks, preserving their number, order, and initial clock. -/
noncomputable section
namespace PeakFlat.FiniteTransferPartition
open PeakFlat.LabeledPhaseTransfer PeakFlat.FiniteTransferResidual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def blocks (A : ℕ→X→L[ℂ] X) : ℕ→List ℕ→List (X→L[ℂ] X)
  | _, [] => []
  | t, k::ks => products A t k :: blocks A (t+k) ks

theorem blocks_length (A : ℕ→X→L[ℂ] X) (t : ℕ) (l : List ℕ) :
    (blocks A t l).length=l.length := by
  induction l generalizing t with
  | nil => rfl
  | cons k ks ih => simp only [blocks,List.length_cons,ih]

theorem blocks_exact (A : ℕ→X→L[ℂ] X) (t : ℕ) (l : List ℕ) (v : X) :
    products A t l.sum v=(blocks A t l).foldr (fun M x=>M x) v := by
  induction l generalizing t with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.sum_cons,products_concat,ContinuousLinearMap.comp_apply,blocks,List.foldr_cons,ih]

theorem block_mem_clock (A : ℕ→X→L[ℂ] X) (t : ℕ) (l : List ℕ) (M : X→L[ℂ] X)
    (hM : M∈blocks A t l) :
    ∃ prefixList k suffixList, l=prefixList++k::suffixList ∧ M=products A (t+prefixList.sum) k := by
  induction l generalizing t with
  | nil => simp [blocks] at hM
  | cons k l ih =>
      simp only [blocks,List.mem_cons] at hM
      rcases hM with rfl|hM
      · exact ⟨[],k,l,rfl,by simp⟩
      · obtain ⟨pre,j,post,he,hA⟩ := ih (t+k) hM
        exact ⟨k::pre,j,post,by simp [he],by simpa only [List.sum_cons,add_assoc] using hA⟩

#print axioms blocks_exact
#print axioms block_mem_clock
end PeakFlat.FiniteTransferPartition

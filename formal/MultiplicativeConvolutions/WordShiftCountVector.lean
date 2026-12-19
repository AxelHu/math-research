import MultiplicativeConvolutions.LetterCountWords
import MultiplicativeConvolutions.AlgebraicSignedClockGroup

/-! The arranged finite words realize exactly their signed count vectors. -/
noncomputable section
namespace MultiplicativeConvolutions.WordShiftCountVector

open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.SignedHaarStationarity
open MultiplicativeConvolutions.MultiArmIncomingBalance
open MultiplicativeConvolutions.LetterCountWords
open MultiplicativeConvolutions.AlgebraicSignedClockGroup
open MultiplicativeConvolutions.ClockSignedCountApproximation
open scoped Classical BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ} {N : ℕ}

def countHom (s : ∀ i,Fin (n i)→ℝ) : IntegerCounts n→+ClockGroup I where
  toFun := countVector s
  map_zero' := countVector_zero s
  map_add' := countVector_add s

theorem countDecompose (q : ∀ i,Fin (n i)→ℕ) :
    (fun i j=>(q i j:ℤ)) =
      ∑ i,∑ j,q i j • (Pi.single i (Pi.single j (1:ℤ)) : IntegerCounts n) := by
  funext i j
  change _=(∑ i',∑ j',q i' j' • (Pi.single i' (Pi.single j' (1:ℤ)) : IntegerCounts n)) i j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne (Ne.symm hk)]
  · intro k _ hk
    exact Finset.sum_eq_zero fun b _=>by simp [Pi.single_eq_of_ne (Ne.symm hk)]

theorem increments_eq_countVector (s : ∀ i,Fin (n i)→ℝ) (q : ∀ i,Fin (n i)→ℕ) :
    (∑ i,∑ j,q i j • increment s ⟨i,j⟩)=countVector s (fun i j=>(q i j:ℤ)) := by
  change _=countHom s _
  rw [countDecompose q,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_nsmul]
  exact congrArg (q i j • ·) (countVector_increment s ⟨i,j⟩).symm

theorem arranged_wordShift_count (s : ∀ i,Fin (n i)→ℝ) (t : ℝ)
    (q : ∀ i,Fin (n i)→ℕ) (b : ∀ i,Fin (n i)) (w : Words n N)
    (hw : ∀ i,(w i).val=arrangedWord (q i) (b i)) :
    (wordShift s t w).val=countVector s (fun i j=>(q i j:ℤ))-diagonal t := by
  have he (i : I) :
      (((w i).val.map (incrementOnArm s i)).sum).val =
        ∑ j,q i j • increment s ⟨i,j⟩ := by
    rw [hw i,sum_arrangedWord]
    change (clockGroup s).subtype (∑ j,q i j • incrementOnArm s i j)=_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _=>map_nsmul (clockGroup s).subtype (q i j) (incrementOnArm s i j)
  change (clockGroup s).subtype
        ((∑ i,((w i).val.map (incrementOnArm s i)).sum) - ⟨diagonal t,diagonal_mem_clockGroup s t⟩)=_
  rw [map_sub,map_sum,←increments_eq_countVector s q]
  congr 1
  exact Finset.sum_congr rfl fun i _=>he i

end MultiplicativeConvolutions.WordShiftCountVector

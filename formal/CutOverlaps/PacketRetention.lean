import CutOverlaps.PacketSwap

/-! Adding all the unselected noise back to a successful subcollection
costs at most two bits per coordinate on any interval of scales. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory Cells
variable {K F : Type*} [Fintype K] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P] (C : F → Space K)
    {m : ℕ} (p : Fin m → Law (Space K)) (S : Finset (Fin m))

def remainder (x : F × Samples p) := ∑ i ∈ Sᶜ, (p i).value (x.2 i)

omit [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F] in
theorem remainder_sum (x : F × Samples p) :
    remainder p S x + noisy C (thin p S) x = noisy C p x := by
  rw [noisy,noisy,thin_value,remainder,aggregate]
  rw [add_left_comm,add_comm (∑ i ∈ Sᶜ, (p i).value (x.2 i)),sum_add_sum_compl]

theorem remainder_independent (k : ℕ) :
    Separate (P.prod (Narrow.copies p)) (observation k (noisy C (thin p S)))
      (label (remainder (F := F) p S)) := by
  apply exchange_independence _ (splitPair p S) (split_probability P p S)
  · intro x y
    apply Cells.stable
    change mesh (2^k) (noisy C (thin p S) (x.1,cross p S x.2 y.2)) =
      mesh (2^k) (noisy C (thin p S) x)
    have h : noisy C (thin p S) (x.1,cross p S x.2 y.2) = noisy C (thin p S) x := by
      rw [noisy,noisy,thin_value,thin_value]
      refine congrArg (C x.1 + ·) (sum_congr rfl ?_)
      intro i hi
      simp [cross,hi]
    rw [h]
  intro x y
  apply Cells.stable
  change remainder p S (y.1,cross p S y.2 x.2) = remainder p S x
  exact sum_congr rfl fun i hi => by
    simp [cross,mem_compl.mp hi]

theorem retain (u k : ℕ) :
    increment (P.prod (Narrow.copies (thin p S))) u k (noisy C (thin p S)) -
      2*Fintype.card K ≤ increment (P.prod (Narrow.copies p)) u k (noisy C p) := by
  have h := perturb (P.prod (Narrow.copies p)) (remainder p S) (noisy C (thin p S))
    u k (remainder_independent P C p S (u+k))
  simp_rw [remainder_sum] at h
  exact h

end CutOverlaps.Dictionary.Packet

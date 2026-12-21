import CutOverlaps.PacketRetention

/-! At any variance above one, a subpacket supplies a single good
line uniformly for all reference laws in one coarse cell. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory Cells
variable {K F : Type*} [Fintype K] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P] (C : F → Space K)
    {m : ℕ} {p : Fin m → Law (Space K)}

def selectionLoss (d : ℕ) := loss d + coarseLoss d + 3*d

theorem successful [Nonempty K] (k : ℕ) (hc : zeroMean p) (hs : short p (2^k))
    (he : 1 ≤ energy p) :
    ∃ u : Space K, ‖u‖ = 1 ∧
      ∀ {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]
        (Q : Measure T) [IsProbabilityMeasure Q] (D : T → Space K), oneCell D →
          H Q k (fun x => project u (D x)) + k - selectionLoss (Fintype.card K) ≤
            increment (Q.prod (Narrow.copies p)) 0 k (noisy D p) := by
  obtain ⟨S,lo,hi⟩ := selection (by positivity) hs he
  obtain ⟨u,hu⟩ := exists_leading (thin p S)
  refine ⟨u,hu.1,?_⟩
  intro T _ _ _ Q _ D hD
  have inc := dyadic_gain Q D k (thin_zeroMean S hc) (thin_short S hs) lo hi hu
  have dec := coarse_sum Q (thin_zeroMean S hc) hi hD
  have take := retain Q D p S 0 k
  rw [increment,zero_add] at take
  unfold selectionLoss
  linarith only [inc,dec,take]

theorem cell_zero (h : oneCell C) : H P 0 C = 0 := by
  rw [read_price]
  apply Shared.known
  intro x y _
  exact h y x

theorem baseline (k : ℕ) (p : Fin m → Law (Space K)) (hC : oneCell C) :
    H P k C - 2*Fintype.card K ≤
      increment (P.prod (Narrow.copies p)) 0 k (noisy C p) := by
  let A (z : F × Samples p) := aggregate p z.2
  let B (z : F × Samples p) := C z.1
  let Q := P.prod (Narrow.copies p)
  have h : Separate Q (observation (0+k) B) (label A) := by
    rw [zero_add]
    intro z
    rw [Set.inter_comm,mul_comm]
    exact independent_labels P (Narrow.copies p) (fun x => mesh (2^k) (C x)) (aggregate p) z
  have e (n : ℕ) : H Q n B = H P n C :=
    fst_price P (Narrow.copies p) (fun x => (Natural.grid K).cell n (C x))
  have a := perturb Q A B 0 k h
  rw [increment,e,e,zero_add,cell_zero P C hC,sub_zero] at a
  have eq : (fun x => A x + B x) = noisy C p := funext fun x => add_comm _ _
  rwa [eq] at a

end CutOverlaps.Dictionary.Packet

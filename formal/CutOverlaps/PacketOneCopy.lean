import CutOverlaps.PacketCopies

/-! One-copy forms of the upper and lower estimates on the same
window. The replication count r is a free positive integer. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Transfer
variable {E L K F : Type*} [Fintype K] {m : ℕ}
    [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    (P : Measure F) [IsProbabilityMeasure P] (X : F → Space K)
    (p : Fin m → Law E) (f : Fin m → E → L) (Y : Fin m → E → Space K)
    (θ : K → Fin 3) (t : ℕ) (z : Space K)

theorem one_copy [Nonempty K] {q r b k : ℕ} {δ η : ℝ} {e : ℕ → F → ℝ}
    (hc : ∀ i < q, current_gap P X (i*k) k δ (e i)) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hr : 0 < r) (hb : 2 * Fintype.card K * 2^k ≤ 2^b) (l : ℕ) :
    2*δ*k*(∑ i ∈ range q, oldRate p f Y θ (t+i*k+b) η) ≤
      (q:ℝ) * (2*δ*k*((4:ℝ)^b/(r*η)) + overhead (Fintype.card K)) +
      (∑ i ∈ range q, ∫ x, e i x ∂P) + 4*Fintype.card K +
      r * (onePrice P X p Y t (q*k+l) z - H P (q*k+l) X + 3*Fintype.card K) := by
  have h := charged P X (repeatRows r p) (repeatRows r f) (repeatRows r Y)
    (owner r m) θ t (fun _ => z) hc hδ hη hr hb l
  simp only [equal_rates p f Y θ r hr,bill,equal_price P X p Y r,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

end CutOverlaps.Dictionary.Packet

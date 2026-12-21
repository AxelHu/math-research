import CutOverlaps.PacketMarginals

/-! The finite packet budget. The full incidence at all sampled
levels is charged to one-group prices and current projection errors. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Transfer
variable {E L K F : Type*} [Fintype K] {m r : ℕ}
    [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    (P : Measure F) [IsProbabilityMeasure P] (X : F → Space K)
    (p : Fin m → Law E) (f : Fin m → E → L) (Y : Fin m → E → Space K)
    (group : Fin m → Fin r) (θ : K → Fin 3) (t : ℕ) (z : Fin r → Space K)

theorem budget [Nonempty K] {q b k : ℕ} {δ η : ℝ} {e : ℕ → F → ℝ}
    (hc : ∀ i < q, current_gap P X (i*k) k δ (e i)) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hr : 0 < r) (hb : 2 * Fintype.card K * 2^k ≤ 2^b) (l : ℕ) :
    (∑ i ∈ range q, credit P p f Y group θ t b k η δ e i) ≤
      4*Fintype.card K + ∑ j, bill P X p Y group t z (q*k+l) j := by
  have lower := long_gain P X p f Y group θ (t := t) hc hδ hη hr hb l (∑ j, z j)
  have upper := pile_budget P X p Y group t z (q*k+l) univ
  have eq : addPile X p Y group t z univ =
      fun x => (∑ j, z j) + combined X p Y t x := by
    funext x
    rw [addPile,pile_all,combined]
    abel
  rw [eq] at upper
  linarith only [lower,upper]

theorem charged [Nonempty K] {q b k : ℕ} {δ η : ℝ} {e : ℕ → F → ℝ}
    (hc : ∀ i < q, current_gap P X (i*k) k δ (e i)) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hr : 0 < r) (hb : 2 * Fintype.card K * 2^k ≤ 2^b) (l : ℕ) :
    2*δ*k*(∑ i ∈ range q, activeRate p f Y group θ (t+i*k+b) η) ≤
      (q:ℝ) * (2*δ*k*((4:ℝ)^b/(r*η)) + overhead (Fintype.card K)) +
      (∑ i ∈ range q, ∫ x, e i x ∂P) +
      4*Fintype.card K + ∑ j, bill P X p Y group t z (q*k+l) j := by
  have h := budget P X p f Y group θ t z hc hδ hη hr hb l
  simp only [credit,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at h
  linarith only [h]

end CutOverlaps.Dictionary.Packet

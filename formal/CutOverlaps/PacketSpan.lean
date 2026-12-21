import CutOverlaps.PacketRemainder

/-! Summation of the short gains over a long dyadic window. The
unused end and the known absolute translation have a bounded total
cost, independent of the number of groups and of the window length. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Transfer
variable {E L K F : Type*} [Fintype K] {m r : ℕ}
    [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    (P : Measure F) [IsProbabilityMeasure P] (X : F → Space K)

theorem telescope (q k l : ℕ) :
    H P (q*k+l) X =
      H P 0 X + (∑ i ∈ range q, increment P (i*k) k X) + increment P (q*k) l X := by
  have h : ∑ i ∈ range q, increment P (i*k) k X = H P (q*k) X - H P 0 X := by
    induction q with
    | zero => simp
    | succ q ih => rw [sum_range_succ,ih,increment,Nat.succ_mul]; ring
  rw [h,increment]
  ring

variable (p : Fin m → Law E) (f : Fin m → E → L) (Y : Fin m → E → Space K)
    (group : Fin m → Fin r) (θ : K → Fin 3)

def credit (t b k : ℕ) (η δ : ℝ) (e : ℕ → F → ℝ) (i : ℕ) :=
  2*δ*k*(activeRate p f Y group θ (t+i*k+b) η - (4:ℝ)^b/(r*η)) -
    (∫ x, e i x ∂P) - overhead (Fintype.card K)

theorem long_gain [Nonempty K] {q t b k : ℕ} {δ η : ℝ} {e : ℕ → F → ℝ}
    (hc : ∀ i < q, current_gap P X (i*k) k δ (e i)) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hr : 0 < r) (hb : 2 * Fintype.card K * 2^k ≤ 2^b)
    (l : ℕ) (z : Space K) :
    H P (q*k+l) X + (∑ i ∈ range q, credit P p f Y group θ t b k η δ e i) -
      4*Fintype.card K ≤ H (P.prod (Narrow.copies p)) (q*k+l)
        (fun x => z+combined X p Y t x) := by
  let Z (x : Samples p) := (2:ℝ)^t • old p Y x
  let Q := P.prod (Narrow.copies p)
  let R := combined X p Y t
  have a : H P 0 X - Fintype.card K ≤ H Q 0 R := cost_independent P _ X Z 0
  have last : increment P (q*k) l X - 2*Fintype.card K ≤ increment Q (q*k) l R :=
    increment_independent P _ X Z _ _
  have steps : (∑ i ∈ range q, increment P (i*k) k X) +
      (∑ i ∈ range q, credit P p f Y group θ t b k η δ e i) ≤
      ∑ i ∈ range q, increment Q (i*k) k R := by
    rw [←sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have inc : increment P (i*k) k X +
        2*δ*k*(activeRate p f Y group θ (t+i*k+b) η - (4:ℝ)^b/(r*η)) -
        (∫ x, e i x ∂P) - overhead (Fintype.card K) ≤ increment Q (i*k) k R :=
      at_grid P X p f Y group θ (hc i (mem_range.mp hi)) hδ hη hr hb
    rw [credit]
    linarith only [inc]
  refine le_trans ?_ (drift_cost Q R (q*k+l) z)
  rw [telescope P X,telescope Q R]
  linarith only [a,last,steps]

end CutOverlaps.Dictionary.Packet

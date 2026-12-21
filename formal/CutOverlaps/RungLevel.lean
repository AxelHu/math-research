import CutOverlaps.RungScatter

/-! The physical shifts in the relative grid are
summed with the same bound. Only nonnegative levels
need to be charged. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Transfer.Board

variable {K : Type*} [Fintype K] {p : Law (Space K)} (q : Board p)

def factor (K : Type*) [Fintype K] : ℝ := 2 * Fintype.card (K → Fin 3)

theorem level (h : ℕ) :
    (Dyadic.euclidean K).ordinary p h ≤
      factor K * ∑ i, p.weight i * q.chargeAt (h+q.L) (p.value i) := by
  simp only [Dyadic.Chart.ordinary,Dyadic.dispersion,Dyadic.express,
    Int.natCast_nonneg,if_true,Int.toNat_natCast,Dyadic.level]
  refine (sum_le_sum fun θ _ => scatter p _ _ _ (q.at_grid h θ)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,factor]
  ring

theorem collect (H : Finset ℕ) :
    ∑ h ∈ H, (Dyadic.euclidean K).ordinary p h ≤
      factor K * ∑ i, p.weight i * ∑ h ∈ H, q.chargeAt (h+q.L) (p.value i) := by
  refine (sum_le_sum fun h _ => q.level h).trans_eq ?_
  rw [←mul_sum,sum_comm]
  simp_rw [mul_sum]

end CutOverlaps.Dictionary.Transfer.Board

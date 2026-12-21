import PlanarPins.Channels

/-! Absorb a uniform small error per pair of arcs without a relative lower bound on any table entry. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Channels

variable {X I J : Type*} [Fintype I] [Fintype J] {a A B ε : ℝ}
  (C : Channels X I J a A B)

/-- Finite tables are padded before applying the two different marginal
bounds. This absorbs the two annular tails even at zero entries. -/
def pad (he : 0 ≤ ε) (hj : Fintype.card J*ε ≤ A) (hi : Fintype.card I*ε ≤ B*a) :
    Channels X I J a (2*A) (2*B) where
  P x i j := C.P x i j+ε
  nonneg x i j := add_nonneg (C.nonneg x i j) he
  row x i := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    linarith only [C.row x i,hj]
  column x j := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    linarith only [C.column x j,hi]
  posA := mul_nonneg (by norm_num) C.posA
  posB := mul_nonneg (by norm_num) C.posB

theorem arc_sum (x y : X) {δ : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (he : 0 ≤ ε) (hj : Fintype.card J*ε ≤ A) (hi : Fintype.card I*ε ≤ B*a)
    (s : Finset J) (piece : I → J → J → ℝ)
    (h : ∀ i j l, l ∈ s → piece i j l ≤ C.P x i j*C.P y i l/δ+ε^2) :
    (∑ i, ∑ j, ∑ l ∈ s, piece i j l) ≤ (C.pad he hj hi).shell x y δ s := by
  unfold shell
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul,sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum,sum_div]
  refine sum_le_sum fun l hl => (h i j l hl).trans ?_
  change _ ≤ (C.P x i j+ε)*(C.P y i l+ε)/δ
  rw [le_div_iff₀ hδ,add_mul,div_mul_cancel₀ _ hδ.ne']
  linarith only [mul_nonneg (C.nonneg x i j) he,mul_nonneg (C.nonneg y i l) he,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg ε)]

end Channels

end PlanarPins

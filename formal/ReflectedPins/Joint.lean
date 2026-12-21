import ReflectedPins.FiniteCharge

/-! Original spatial and joint entropy sums and their common terminal interval. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


namespace Rows

variable {n b a : ℕ} {p q E s t : ℝ} (R : Rows n p q E)

def mark (j : ℕ) : ℝ := if j ∈ R.S then 1 else 0

/-- Joint information is measured on positions 1,...,n. The proof does
not require a pointwise estimate outside the summed excess. -/
structure Joint (s t : ℝ) where
  value : ℕ → ℝ
  source : (s-1)*n ≤ R.X n+E
  pins : t*n ≤ (∑ i ∈ range n, value (i+1))+E
  budget : (∑ i ∈ range n, max (R.x (i+1)+value (i+1)-p-2*R.mark (i+1)) 0) ≤ E
  suffix : ∀ a ≤ n, q*((n:ℝ)-a) ≤ (∑ i ∈ Ico a n, value (i+1))+E

theorem total_mark : (∑ i ∈ range n, R.mark (i+1)) = (R.S.card:ℝ) := by
  have he : (range (n+1)).filter (fun i => i ∈ R.S) = R.S := by
    ext i
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨mem_range.mpr (by have := R.support_limit h;omega),h⟩⟩
  have hn : 0 ∉ R.S := fun h => (by have := R.start 0 h;omega)
  have h₀ : R.mark 0 = 0 := if_neg hn
  have hh := sum_range_succ' R.mark n
  rw [h₀,add_zero] at hh
  rw [←hh]
  unfold mark
  rw [←sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

namespace Joint

variable {R} (T : R.Joint s t)
include T

theorem budget_on {S : Finset ℕ} (h : S ⊆ range n) :
    (∑ i ∈ S, R.x (i+1))+(∑ i ∈ S, T.value (i+1)) ≤
      p*S.card+2*(∑ i ∈ S, R.mark (i+1))+E := by
  let z (i : ℕ) := R.x (i+1)+T.value (i+1)-p-2*R.mark (i+1)
  have he : (∑ i ∈ S, z i) ≤ E :=
    (sum_le_sum (fun i _ => le_max_left (z i) 0)).trans
      ((sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_max_right _ _)).trans T.budget)
  unfold z at he
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at he
  linarith only [he]

theorem amount :
    (s+t-(p+1))*n ≤ 2*R.S.card+3*E := by
  have hh := T.budget_on (S:=range n) (by rfl)
  rw [card_range,R.total_mark] at hh
  have hs := T.source
  unfold X at hs
  linarith only [hh,hs,T.pins]

theorem tail (ha : a ≤ n) (h : ∀ u ∈ R.S, u ≤ a) :
    R.X n-R.X a ≤ (p-q)*((n:ℝ)-a)+2*E := by
  have he : Ico a n ⊆ range n := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  have hh := T.budget_on he
  have hz : (∑ i ∈ Ico a n, R.mark (i+1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact if_neg fun h' => (Nat.not_lt.mpr (h _ h')) (Nat.lt_succ_of_le (mem_Ico.mp hi).1)
  rw [hz,Nat.card_Ico,Nat.cast_sub ha,sum_Ico_eq_sub (fun i => R.x (i+1)) ha] at hh
  unfold X
  linarith only [hh,T.suffix a ha]

end Joint
end Rows

end ReflectedPins

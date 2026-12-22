import EntropySecondOrder.DeletionProduct
import EntropySecondOrder.HitEntropy
import EntropySecondOrder.SparseLoss

/-!
# Summing the entropy powers for the deletion packing
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

namespace Sparse

variable {n : ℕ} (q : Set.Ioo (0:ℝ) 1)

def fullEntropy (q : Set.Ioo (0:ℝ) 1) (s : ℝ) (n : ℕ) :=
  output q s (univ : Finset (Index n))

def deficit (q : Set.Ioo (0:ℝ) 1) (s : ℝ) (n : ℕ) :=
  (∑ j : Index n, (1/(n:ℝ)) * exp (2*output q s (univ.erase j))) -
    exp (2*fullEntropy q s n)

theorem packing (hn : 0 < n) (i : Index n) :
    (∑ j : Index n, if i ∈ univ.erase j then 1/(n:ℝ) else 0) = 1 := by
  have hf : univ.filter (fun j : Index n => i ∈ univ.erase j) = univ.erase i := by
    ext j
    simp only [mem_filter,mem_univ, mem_erase,true_and,and_true,ne_comm]
  rw [← sum_filter,hf,sum_const,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_option,Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul]
  field_simp

theorem deletion_weight (hn : 0 < n) :
    (∑ _j : Index n, 1/(n:ℝ)) = 1 + 1/(n:ℝ) := by
  rw [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp

theorem nonempty_block (hn : 0 < n) (i : Index n) : (univ.erase i).Nonempty := by
  rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_option,
    Fintype.card_fin,Nat.add_sub_cancel]
  exact hn

theorem lower_single {a b v : ℝ} (h : a ≤ b + v) :
    exp (2*a) - 2*v*exp (2*a) ≤ exp (2*b) := by
  have ht := add_one_le_exp (2*b-2*a)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right h (exp_pos (2*a)).le]

theorem scaled_deficit (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    exp (2*countableEntropy (law q n).p (subTotal univ)) -
       2*beta s*(n*(q:ℝ))*exp (2*fullEntropy q s n) ≤ n*deficit q s n := by
  let m := fullEntropy q s n
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have ht (i : Fin n) : exp (2*m) - 2*(beta s*q)*exp (2*m) ≤
      exp (2*output q s (univ.erase (some i))) := by
    rw [erase_some]
    unfold m fullEntropy
    rw [full]
    exact lower_single (deletion q hs i)
  have h := sum_le_sum (s := univ) fun i _ => ht i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [deficit,← mul_sum,mul_sub,← mul_assoc (n:ℝ) (1/(n:ℝ)),mul_one_div_cancel hn',one_mul,
    Fintype.sum_option,erase_none q n hs]
  unfold m at h
  linarith only [h]

end Sparse
end EntropySecondOrder.Example

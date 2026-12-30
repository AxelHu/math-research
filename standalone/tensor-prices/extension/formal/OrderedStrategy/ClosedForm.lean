module

public import OrderedStrategy.Target
public import Mathlib.Algebra.GroupWithZero.Units.Equiv

@[expose] public section

/-!
# Closed form for the orbit adjustment

Only the leading term in the final variable of the carry kernel
contributes. The ordinary digit-carry identity determines its sum,
so no factorial congruence is needed.
-/

namespace OrderedPhases.Strategy

open Finset OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime]

theorem sum_falling (a : ZMod p) (n : ℕ) (hn : n ≤ p-1) :
    ∑ t : ZMod p, falling n a t = if n = p-1 then -1 else 0 := by
  let u := fun i : ℕ => if i < n then -(a*i) else 1
  let v := fun i : ℕ => if i < n then (1 : ZMod p) else 0
  have ht (t : ZMod p) : falling n a t = ∏ i ∈ range (p-1), (t*v i+u i) := by
    refine prod_subset_one_on_sdiff (range_mono hn) ?_ ?_
    · intro i hi
      have he := (mem_sdiff.mp hi).2
      rw [mem_range] at he
      simp [u,v,he]
    intro i hi
    simp [u,v,mem_range.mp hi,sub_eq_add_neg]
  simp only [ht]
  rw [sum_affine_product _ (card_range _) u v]
  by_cases he : n = p-1
  · rw [ite_eq_left he]
    have hv : ∀ i ∈ range (p-1), v i = 1 := by
      intro i hi
      exact ite_eq_left (show i < n by rw [he]; exact mem_range.mp hi)
    rw [prod_eq_one hv]
  rw [ite_eq_right he, prod_eq_zero (mem_range.mpr (lt_of_le_of_ne hn he))
    (show v n = 0 from ite_eq_right (lt_irrefl _)), neg_zero]

theorem kernel_last_sum (a h : ZMod p) : ∑ t, kernel a h t = 1 := by
  have hu : ∑ t, kernel (1 : ZMod p) 1 t = 1 := by
    have hc := congrArg (fun n : ℤ => (n : ZMod p)) (carry_sum (1 : ZMod p))
    simpa only [Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one,
      carry_kernel, one_mul] using hc
  rw [← hu]
  unfold kernel
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp only [div_eq_mul_inv, ← mul_sum, ← sum_mul,
    sum_falling _ (p-1-k) (Nat.sub_le _ _)]
  by_cases he : k = 0
  · subst k
    simp [falling]
  have hs : p-1-k ≠ p-1 :=
    (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k) (mem_range.mp hk)) (Nat.pos_of_ne_zero he)).ne
  simp [hs]

theorem offset_indicator (a f h : ZMod p) :
    offset a f h = if h = 0 then 0 else -f := by
  by_cases hh : h = 0
  · simp [hh, offset, ZMod.card, nsmul_eq_mul]
  have hu : (∑ q, kernel a h (q*h)) = ∑ t, kernel a h t :=
    Fintype.sum_equiv (Equiv.mulRight₀ h hh) _ _ (fun _ => rfl)
  simp only [offset, piece, sum_neg_distrib, ← mul_sum, hu, kernel_last_sum,
    mul_one, ite_eq_right hh]

theorem payoff_closed {I : Type*} [Fintype I] (f g : I → ZMod p) :
    (p : ℤ)*payoffInt f g = ((total f).val : ℤ) -
      ∑ j : I × ZMod p, if high f g j = 0 then 0 else ((-(f j.1)).val : ℤ) := by
  rw [payoff_spec]
  simp only [totalOffset, offset_indicator, apply_ite ZMod.val, ZMod.val_zero,
    Nat.cast_ite, Nat.cast_zero]

end OrderedPhases.Strategy

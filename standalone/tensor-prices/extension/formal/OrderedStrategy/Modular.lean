module

public import OrderedStrategy.Witness

@[expose] public section

/-!
# The modular obstruction already appears with two blocks

Compare two families in which only the high digit of site k varies.
Their k-block column sums agree over the integers. At every other
site both families are constant, so their column sums agree modulo p.
The same test gives one on the target. This test need not be an
integer relation.
-/

namespace OrderedPhases.Strategy

open Finset OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
    {Y : Type} [CommGroup Y] (v : Digits p Y) {k l : I}

/-- The two families correspond to r = 0 and r = 1. -/
def pin (k l : I) (r t : ZMod p) (i : I) :=
  if i = k then v.pair 1 t else if i = l then v.pair (r-1) 0 else v.pair 0 0

theorem pin_total (hne : k ≠ l) (r t : ZMod p) :
    total (rowLow v (pin v k l r t)) = r := by
  have hu : ∀ i, v.low (pin v k l r t i) =
      (if i = k then 1 else 0) + (if i = l then r-1 else 0) := by
    intro i
    by_cases hi : i = k
    · subst i
      simp [pin, hne, v.low_pair]
    simp only [pin, ite_eq_right hi, zero_add]
    split <;> exact v.low_pair _ _
  simp only [total, rowLow, Function.comp_apply, hu, sum_add_distrib]
  simp

theorem pin_main (hne : k ≠ l) (a r t : ZMod p) :
    readout v (k,a) (pin v k l r t) = v.pair 1 (t+a*r) := by
  change pin v k l r t k * v.shift (a * total (rowLow v (pin v k l r t))) = _
  rw [pin_total v hne]
  simp only [pin, ite_true, v.pair_shift]

theorem pin_other (hne : k ≠ l) {i : I} (hi : i ≠ k) (a r t : ZMod p) :
    readout v (i,a) (pin v k l r t) = v.pair (if i = l then r-1 else 0) (a*r) := by
  change pin v k l r t i * v.shift (a * total (rowLow v (pin v k l r t))) = _
  rw [pin_total v hne]
  simp only [pin, ite_eq_right hi]
  split <;> rw [v.pair_shift, zero_add]

theorem pin_main_sum {A : Type*} [AddCommMonoid A] (hne : k ≠ l)
    (φ : Y → A) (a r : ZMod p) :
    ∑ t, φ (readout v (k,a) (pin v k l r t)) = ∑ t, φ (v.pair 1 t) := by
  simp only [pin_main v hne]
  exact Fintype.sum_equiv (Equiv.addRight (a*r)) _ _ (fun _ => rfl)

theorem pin_local_divisible {A : Type*} [AddCommGroup A] (hne : k ≠ l) {q : (I → Y) → A}
    (hq : Local (fun j x => readout v j x) q) :
    ∃ b : A, p • b = (∑ t, q (pin v k l 1 t)) - ∑ t, q (pin v k l 0 t) := by
  obtain ⟨h,hh⟩ := hq
  let F (j : I × ZMod p) (r : ZMod p) := ∑ t, h j (readout v j (pin v k l r t))
  have hd : ∀ j, ∃ b : A, p • b = F j 1 - F j 0 := by
    rintro ⟨i,a⟩
    unfold F
    by_cases hi : i = k
    · subst i
      refine ⟨0, ?_⟩
      rw [pin_main_sum v hne, pin_main_sum v hne, smul_zero, sub_self]
    simp only [pin_other v hne hi, sum_const, card_univ, ZMod.card]
    exact ⟨_, smul_sub _ _ _⟩
  choose c hc using hd
  refine ⟨∑ j, c j, ?_⟩
  simp only [hh]
  rw [sum_comm (f := fun t j => h j (readout v j (pin v k l 1 t))),
    sum_comm (f := fun t j => h j (readout v j (pin v k l 0 t))), ← sum_sub_distrib, smul_sum]
  exact sum_congr rfl fun j _ => hc j

theorem pin_local (hne : k ≠ l) {q : (I → Y) → ZMod p}
    (hq : Local (fun j x => readout v j x) q) :
    ∑ t, q (pin v k l 1 t) = ∑ t, q (pin v k l 0 t) := by
  obtain ⟨b,hb⟩ := pin_local_divisible v hne hq
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul] at hb
  exact sub_eq_zero.mp hb.symm

theorem offset_zero_low (a h : ZMod p) : offset a 0 h = 0 := by
  simp [offset, piece]

theorem offset_zero_high (a f : ZMod p) : offset a f 0 = 0 := by
  simp [offset, ZMod.card, nsmul_eq_mul]

theorem pin_offset (hne : k ≠ l) (r : ZMod p) (hr : r = 0 ∨ r = 1) :
    (∑ t, totalOffset (rowLow v (pin v k l r t)) (rowHigh v (pin v k l r t))) =
      ∑ a : ZMod p, ∑ t : ZMod p, ((offset a 1 t).val : ℤ) := by
  unfold totalOffset
  rw [sum_comm, Fintype.sum_prod_type, sum_eq_single_of_mem k (mem_univ _)]
  · refine sum_congr rfl fun a _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight (a*r)) _ _ fun t => ?_
    simp only [high, pin_total v hne]
    simp only [rowLow, rowHigh, Function.comp_apply, pin, ite_true,
      v.low_pair, v.high_pair, Equiv.coe_addRight]
  intro i _ hi
  refine sum_eq_zero fun a _ => sum_eq_zero fun t _ => ?_
  simp only [high, pin_total v hne]
  simp only [rowLow, rowHigh, Function.comp_apply, pin, ite_eq_right hi]
  rcases hr with rfl | rfl <;> split <;>
    simp [v.low_pair, v.high_pair, offset_zero_high, offset_zero_low]

theorem pin_target (hne : k ≠ l) :
    (∑ t, target v (pin v k l 1 t)) - (∑ t, target v (pin v k l 0 t)) = 1 := by
  let T (r t : ZMod p) := payoffInt (rowLow v (pin v k l r t)) (rowHigh v (pin v k l r t))
  have h : (∑ t, T 1 t) - (∑ t, T 0 t) = 1 := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    rw [mul_sub, mul_sum, mul_sum]
    simp only [T, payoff_spec, pin_total v hne, sum_sub_distrib, pin_offset v hne 0 (.inl rfl),
      pin_offset v hne 1 (.inr rfl), ZMod.val_one, ZMod.val_zero]
    simp [ZMod.card]
  simpa only [T, target, payoff, Int.cast_sub, Int.cast_sum, Int.cast_one] using
    congrArg (fun n : ℤ => (n : ZMod p)) h

theorem nonlocal_of_two (hi : 2 ≤ Fintype.card I) :
    ¬Local (fun (j : I × ZMod p) x => readout v j x) (target v) := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hi
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  intro h
  have he := pin_target v hij
  rw [pin_local v hij h, sub_self] at he
  exact zero_ne_one he

end OrderedPhases.Strategy

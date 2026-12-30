import PrimeObstruction.ExpLog

/-! # Divided convolution powers of a primitive series -/

noncomputable section
namespace PrimeObstruction.Series.Exp

open Finset
variable {ι : Type*}

lemma conv_unit (P : Coeff ι) (s : Tests ι) : conv P unit s = P s := by
  induction s generalizing P with
  | nil => simp [conv, unit]
  | cons x s ih =>
    change head (conv P unit) x s = _
    simp only [head_conv, ih]
    simp [head, unit]

/-- The nth summand in the noncommutative exponential. -/
def term (P : Coeff ι) : ℕ → Coeff ι
  | 0 => unit
  | n+1 => fun l => ((n : ℚ)+1)⁻¹ * conv P (term P n) l

@[simp] lemma term_zero (P : Coeff ι) : term P 0 = unit := rfl

lemma term_succ (P : Coeff ι) (n : ℕ) :
    term P (n+1) = fun l => ((n : ℚ)+1)⁻¹ * conv P (term P n) l := rfl

lemma term_raise (P : Coeff ι) (n : ℕ) (s : Tests ι) :
    conv P (term P n) s = ((n : ℚ)+1) * term P (n+1) s := by
  rw [term_succ, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

@[simp] lemma term_one (P : Coeff ι) (s : Tests ι) : term P 1 s = P s := by
  simp [term_succ, conv_unit]

lemma term_zero_of_lt {P : Coeff ι} (h : P [] = 0)
    {n : ℕ} {s : Tests ι} (hs : s.length < n) : term P n s = 0 := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [term_succ, conv, cut]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    cases i with
    | zero => simp [h]
    | succ i => exact mul_eq_zero_of_right _ (ih (by rw [List.length_drop]; omega))

/-- Splitting a total weight n+1 between two parts of an ordered decomposition. -/
lemma split_weight (f g : ℕ → ℚ) (n : ℕ) :
    ((n : ℚ)+1) * (∑ i ∈ range (n+1+1), f i * g (n+1-i)) =
      (∑ i ∈ range (n+1), ((i : ℚ)+1) * f (i+1) * g (n-i)) +
      ∑ i ∈ range (n+1), f i * (((n-i : ℕ) : ℚ)+1) * g (n-i+1) := by
  let u : ℕ → ℚ := fun i => (i : ℚ) * f i * g (n+1-i)
  let v : ℕ → ℚ := fun i => f i * ((n+1-i : ℕ) : ℚ) * g (n+1-i)
  calc
    _ = (∑ i ∈ range (n+1+1), u i) + ∑ i ∈ range (n+1+1), v i := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hi)
      dsimp [u, v]
      rw [Nat.cast_sub hi', Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by
      rw [sum_range_succ' u, sum_range_succ v]
      simp only [u, v, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.sub_self,
        Nat.cast_succ, Nat.succ_sub_succ_eq_sub]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega, Nat.cast_succ]

lemma grid_term {P : Coeff ι} (h : Primitive P) (n : ℕ) (s t : Tests ι) :
    grid (mix P) (fun a b =>
      ∑ i ∈ range (n+1), term P i a * term P (n-i) b) s t =
      ((n : ℚ)+1) * (∑ i ∈ range (n+1+1), term P i s * term P (n+1-i) t) := by
  have e : mix P = fun a b => P a * unit b + unit a * P b := by
    funext a b
    exact h a b
  rw [e, grid_primitive, split_weight (fun i => term P i s) (fun i => term P i t) n]
  simp only [mul_sum, cut_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [← mul_assoc]
    rw [cut_scale_right, ← term_raise]
    rfl
  · refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_left_comm _ (term P i s), cut_scale]
    rw [mul_assoc, ← term_raise]
    rfl

lemma mix_term {P : Coeff ι} (h : Primitive P) (n : ℕ) (s t : Tests ι) :
    mix (term P n) s t = ∑ i ∈ range (n+1), term P i s * term P (n-i) t := by
  induction n generalizing s t with
  | zero => simp [mix_unit]
  | succ n ih =>
    have e : mix (term P n) =
        fun a b => ∑ i ∈ range (n+1), term P i a * term P (n-i) b := by
      funext a b
      exact ih a b
    rw [term_succ, mix_scale, mix_conv, e, grid_term h, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]

end PrimeObstruction.Series.Exp

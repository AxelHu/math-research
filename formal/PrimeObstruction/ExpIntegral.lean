import PrimeObstruction.ExpProduct

/-! # Simultaneous payment of all logarithmic and factorial denominators -/

noncomputable section
namespace PrimeObstruction.Series.Exp

open Finset
variable {ι : Type*}

def Whole (q : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = q

lemma Whole.zero : Whole 0 := ⟨0, by simp⟩

lemma Whole.scale {q : ℚ} (h : Whole q) (z : ℤ) : Whole ((z : ℚ) * q) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨z*w, by simp⟩

lemma Whole.sum {α : Type*} {a : Finset α} {f : α → ℚ}
    (h : ∀ i ∈ a, Whole (f i)) : Whole (∑ i ∈ a, f i) := by
  classical
  induction a using Finset.induction_on with
  | empty => rw [sum_empty]; exact Whole.zero
  | @insert i a hi ih =>
    obtain ⟨v, hv⟩ := h i (mem_insert_self _ _)
    obtain ⟨w, hw⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ⟨v+w, by rw [Int.cast_add, hv, hw, sum_insert hi]⟩

/-- After a preceding logarithms of degree product b, the n remaining
    logarithms must be weighted with (a+n)! in place of n!. -/
def budget (c a n b : ℕ) : ℚ :=
  (multiplier c : ℚ)^a * fac n / (fac (a+n) * b)

lemma budget_empty (c n : ℕ) : budget c 0 n 1 = 1 := by
  simp [budget, (fac_pos n).ne']

lemma budget_whole {c a : ℕ} (hc : 0 < c) (j : ℕ → ℕ)
    (hp : ∀ k ∈ range a, 0 < j k) (hs : ∑ k ∈ range a, j k ≤ c) :
    Whole (budget c a 0 (∏ k ∈ range a, j k)) := by
  have hd := denominator_dvd hc hp hs
  rw [card_range] at hd
  obtain ⟨v, hv⟩ := hd
  have hprod : (∏ k ∈ range a, j k) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun k hk => (hp k hk).ne')
  refine ⟨v, ?_⟩
  rw [budget, fac_zero, mul_one, Nat.add_zero, eq_div_iff
    (mul_ne_zero (fac_pos a).ne' (Nat.cast_ne_zero.mpr hprod)), mul_comm]
  unfold fac
  exact_mod_cast hv.symm

lemma budget_step (c a n b i : ℕ) (X Y : ℚ) :
    budget c a (n+1) b * ((n : ℚ)+1)⁻¹ * ((multiplier c : ℚ) * X / i * Y) =
      X * (budget c (a+1) n (b*i) * Y) := by
  simp only [budget, fac_succ n, Nat.succ_add, Nat.add_succ, Nat.cast_mul, pow_succ]
  have h : (n : ℚ)+1 ≠ 0 := by positivity
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

/-- Prepend a new nonempty degree to the allocated initial segment. -/
def prepend (i : ℕ) (j : ℕ → ℕ) : ℕ → ℕ
  | 0 => i
  | k+1 => j k

variable [Fintype ι]

lemma term_whole_aux {c : ℕ} (hc : 0 < c) (r : ι → ℤ)
    (n a : ℕ) (j : ℕ → ℕ) (l : Tests ι)
    (hp : ∀ k ∈ range a, 0 < j k)
    (hs : (∑ k ∈ range a, j k) + l.length ≤ c) :
    Whole (budget c a n (∏ k ∈ range a, j k) * term (logarithm c r) n l) := by
  induction n generalizing a j l with
  | zero =>
    cases l with
    | nil =>
      rw [term_zero, unit, mul_one]
      exact budget_whole hc j hp (by simpa using hs)
    | cons x l =>
      rw [term_zero, unit, mul_zero]
      exact Whole.zero
  | succ n ih =>
    simp only [term_succ, conv, cut, ← mul_assoc, mul_sum]
    apply Whole.sum
    intro i hi
    rw [mem_range] at hi
    by_cases hz : i = 0
    · subst i
      simp only [List.take_zero, logarithm_nil, mul_zero, zero_mul]
      exact Whole.zero
    have hp' : ∀ k ∈ range (a+1), 0 < prepend i j k := by
      intro k hk
      rw [mem_range] at hk
      cases k with
      | zero => exact Nat.pos_of_ne_zero hz
      | succ k => exact hp k (mem_range.mpr (by omega))
    have hs' : (∑ k ∈ range (a+1), prepend i j k) + (l.drop i).length ≤ c := by
      rw [sum_range_succ', List.length_drop]
      change (∑ k ∈ range a, j k) + i + (l.length-i) ≤ c
      omega
    have h := ih (a+1) (prepend i j) (l.drop i) hp' hs'
    rw [prod_range_succ'] at h
    have hi' : (l.take i).length = i := by
      rw [List.length_take, min_eq_left (by omega)]
    rw [logarithm_formula, hi', mul_assoc _ (_ / _) _, budget_step]
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
      h.scale ((-1 : ℤ)^(i-1) * moment r (l.take i))

lemma term_whole {c : ℕ} (hc : 0 < c) (r : ι → ℤ)
    (n : ℕ) (l : Tests ι) (hl : l.length ≤ c) :
    Whole (term (logarithm c r) n l) := by
  simpa only [range_zero, prod_empty, budget_empty, one_mul] using
    term_whole_aux hc r n 0 (fun _ => 1) l (by simp) (by simpa using hl)

lemma total_whole {c : ℕ} (hc : 0 < c) (r : ι → ℤ)
    (l : Tests ι) (hl : l.length ≤ c) :
    Whole (total (logarithm c r) c l) :=
  Whole.sum (fun n _ => term_whole hc r n l hl)

end PrimeObstruction.Series.Exp

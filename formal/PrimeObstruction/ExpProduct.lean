import PrimeObstruction.ExpPower

/-! # Group-like identity through a finite total degree -/

noncomputable section
namespace PrimeObstruction.Series.Exp

open Finset
variable {ι : Type*}

lemma triangle (c : ℕ) (f g : ℕ → ℚ)
    (h : ∀ i j, c < i+j → f i * g j = 0) :
    (∑ n ∈ range (c+1), ∑ i ∈ range (n+1), f i * g (n-i)) =
      (∑ i ∈ range (c+1), f i) * ∑ j ∈ range (c+1), g j := by
  calc
    _ = ∑ i ∈ range (c+1), ∑ j ∈ range (c-i+1), f i * g j := by
      rw [sum_sigma', sum_sigma' (range (c+1)) (fun i => range (c-i+1))]
      refine sum_bij' (fun a _ => ⟨a.2, a.1-a.2⟩)
        (fun b _ => ⟨b.1+b.2, b.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        simp only [mem_sigma, mem_range] at ha ⊢
        omega
      · intro b hb
        simp only [mem_sigma, mem_range] at hb ⊢
        omega
      · rintro ⟨n, i⟩ ha
        simp only [mem_sigma, mem_range] at ha
        simp [Nat.add_sub_of_le (show i ≤ n by omega)]
      · rintro ⟨i, j⟩ _
        simp
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      exact h i j (by rw [mem_range] at hj; omega)

/-- Finite exponential, with no coefficients needed above degree c. -/
def total (P : Coeff ι) (c : ℕ) : Coeff ι :=
  fun s => ∑ n ∈ range (c+1), term P n s

lemma total_product {P : Coeff ι} (h : Primitive P) (h0 : P [] = 0)
    {c : ℕ} (s t : Tests ι) (hc : s.length+t.length ≤ c) :
    mix (total P c) s t = total P c s * total P c t := by
  unfold total
  rw [mix_sum]
  simp_rw [mix_term h]
  apply triangle c (fun i => term P i s) (fun j => term P j t)
  intro i j hij
  by_cases hi : s.length < i
  · exact mul_eq_zero_of_left (term_zero_of_lt h0 hi) _
  · exact mul_eq_zero_of_right _ (term_zero_of_lt h0 (by omega))

lemma total_unit {P : Coeff ι} (h0 : P [] = 0) (c : ℕ) :
    total P c [] = 1 := by
  rw [total, sum_eq_single_of_mem 0 (by simp)]
  · rfl
  · intro i _ hi
    exact term_zero_of_lt h0 (Nat.pos_of_ne_zero hi)

lemma total_linear {P : Coeff ι} (h0 : P [] = 0) {c : ℕ} (hc : 0 < c)
    (x : ι → ℤ) : total P c [x] = P [x] := by
  rw [total, sum_eq_single_of_mem 1 (mem_range.mpr (by omega)), term_one]
  intro i _ hi
  by_cases hi' : i = 0
  · subst i
    rfl
  · exact term_zero_of_lt h0 (by simp; omega)

lemma total_balanced {Q : Type*} [Fintype ι] (c : ℕ) {r : ι → ℤ}
    {π : ι → Q} (h : Balanced r π) (l : Tests Q) (hl : l ≠ []) :
    total (logarithm c r) c (l.map (fun v => v ∘ π)) = 0 := by
  apply sum_eq_zero
  intro i _
  cases i with
  | zero =>
    cases l with
    | nil => contradiction
    | cons x l => rfl
  | succ i =>
    simp only [term_succ, conv, cut]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro j _
    rw [← List.map_take, logarithm_balanced c h, zero_mul]

end PrimeObstruction.Series.Exp

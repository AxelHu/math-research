import CutOverlaps.Thresholds

/-! Summing the word and ambiguity probabilities. The scale need
only satisfy N(i) ≥ n+i. The dyadic schedule of the paper has this
property even with unit leading coefficient. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

def ambiguityBudget (m n : ℕ) := (1/4:ℝ)^n / (m:ℝ)^n

def budget (m n N : ℕ) := (1/4:ℝ)^N + ambiguityBudget m n

theorem budget_nonneg (m n N : ℕ) : 0 ≤ budget m n N := by
  unfold budget ambiguityBudget
  positivity

theorem dyadic_schedule {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (i : ℕ) :
    n+i ≤ c*n*2^i := by
  have m : n ≤ c*n := le_mul_of_one_le_left (Nat.zero_le _) hc
  induction i with
  | zero => simpa using m
  | succ i ih =>
    rw [pow_succ,←mul_assoc]
    omega

theorem geometric_budget (t : Finset ℕ) : ∑ i ∈ t, (1/4:ℝ)^i ≤ 4/3 := by
  have z : (0:ℝ) ≤ 1/4 := by norm_num
  have o : (1/4:ℝ) < 1 := by norm_num
  have s := summable_geometric_of_lt_one z o
  calc
    _ ≤ ∑' i : ℕ, (1/4:ℝ)^i := s.sum_le_tsum t (fun _ _ => by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one z o]; norm_num

theorem sum_budget {m n : ℕ} (hm : 0 < m) (t : Finset ℕ) (card : t.card ≤ m^n)
    {N : ℕ → ℕ} (scale : ∀ i ∈ t, n+i ≤ N i) :
    ∑ i ∈ t, budget m n (N i) ≤ 7/3 * (1/4:ℝ)^n := by
  have h : (0:ℝ) ≤ 1/4 := by norm_num
  have g : (1/4:ℝ) ≤ 1 := by norm_num
  have b : (∑ i ∈ t, (1/4:ℝ)^N i) ≤ (1/4:ℝ)^n * (4/3) := by
    calc
      _ ≤ ∑ i ∈ t, (1/4:ℝ)^(n+i) := Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one h g (scale i hi)
      _ = (1/4:ℝ)^n * ∑ i ∈ t, (1/4:ℝ)^i := by simp only [pow_add,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (geometric_budget _) (by positivity)
  have a : (∑ _ ∈ t, ambiguityBudget m n) ≤ (1/4:ℝ)^n := by
    rw [Finset.sum_const,nsmul_eq_mul,ambiguityBudget]
    calc
      _ ≤ (m:ℝ)^n * ((1/4:ℝ)^n / (m:ℝ)^n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  unfold budget
  rw [Finset.sum_add_distrib]
  linarith only [a,b]

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A)

theorem Level.budget_bound (r : Level A) {n s N : ℕ} {G : Set (Path A)}
    (len : spanLength n s r.k ≤ N)
    (rare : r.rare ⊆ light p (spanLength n s r.k) (wordFloor (Fintype.card A) N))
    (amb : ∀ i < r.k, p.law.real (r.ambiguous i ∩ (shift ((i:ℤ)*s) ⁻¹' G)) ≤
      ambiguityBudget (Fintype.card A) n) :
    r.small p s G (budget (Fintype.card A) n N) :=
  fun i hi => add_le_add ((measureReal_mono rare).trans (light_decay p len)) (amb i hi)

end CutOverlaps

import CutOverlaps.GuardSlots
import CutOverlaps.Budget

/-! The count of alternative spellings is charged against the
exponential rate supplied by simultaneous section testing. We
keep all t+2 alternative targets in the count. -/

noncomputable section
namespace CutOverlaps

def rateEnough (m h K : ℕ) (c : ℝ) : Prop :=
  (h:ℝ) * (3 * Real.log m + 4 * Real.log 2) ≤ c * K

theorem rate_from_bits (m h K : ℕ) {γ c : ℝ}
    (unit : c = γ * Real.log 2)
    (hγ : (h:ℝ) * (3 * (Real.log m / Real.log 2) + 4) ≤ γ * K) :
    rateEnough m h K c := by
  have a := log_two_pos
  have b := mul_le_mul_of_nonneg_right hγ a.le
  unfold rateEnough
  rw [unit]
  field_simp at b
  linarith only [b]

theorem tests_decay {m h K n a : ℕ} (hm : 0 < m) (hn : 0 < n)
    (na : n = a*h) {c : ℝ} (hc : 0 ≤ c) (hc' : rateEnough m h K c)
    (t : ℕ) :
    ((m:ℝ)^n)^(t+2) * Real.exp (-((slots a K t:ℝ)*c)) ≤
      ambiguityBudget m n * (1/2:ℝ)^(t+1) := by
  have b := log_two_pos
  have l := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have f : (n:ℝ) = a*h := by exact_mod_cast na
  have s : (n:ℝ) * (3*Real.log m + 4*Real.log 2) ≤ (K:ℝ)*a*c := by
    rw [f]
    calc
      _ = (a:ℝ) * (h * (3*Real.log m + 4*Real.log 2)) := by ring
      _ ≤ (a:ℝ) * (c*K) := mul_le_mul_of_nonneg_left hc' (by positivity)
      _ = _ := by ring
  have u : ((t:ℝ)+1)*((n:ℝ) * (3*Real.log m + 4*Real.log 2)) ≤ (slots a K t:ℝ)*c := by
    refine (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ (t:ℝ)+1)).trans ?_
    unfold slots
    push_cast
    rw [←mul_assoc,←mul_assoc]
    gcongr
    nlinarith
  have v : (1:ℝ) ≤ n := by exact_mod_cast hn
  have w : (t:ℝ)+1 ≤ (2*(t:ℝ)+2)*n :=
    (show (t:ℝ)+1 ≤ 2*t+2 by linarith [Nat.cast_nonneg (α := ℝ) t]).trans
      (le_mul_of_one_le_right (by positivity) v)
  have e : (1/4:ℝ)^n = Real.exp (-((n:ℝ)*(2*Real.log 2))) := by
    rw [Real.exp_neg,Real.exp_nat_mul,show 2*Real.log 2 =
      Real.log 2 + Real.log 2 by ring,Real.exp_add,Real.exp_log (by norm_num),←inv_pow]
    norm_num
  have y : (1/2:ℝ)^(t+1) = Real.exp (-(((t+1:ℕ):ℝ)*Real.log 2)) := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),←inv_pow,one_div]
  unfold ambiguityBudget
  rw [e,y,exp_card hm,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_sub,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have j : 0 ≤ (t:ℝ) * n * Real.log m := by positivity
  have d : 0 ≤ (t:ℝ) * n * Real.log 2 := by positivity
  linarith only [u,j,d,mul_le_mul_of_nonneg_right w b.le]

theorem sum_tests {m h K n a : ℕ} (hm : 0 < m) (hn : 0 < n)
    (na : n = a*h) {c : ℝ} (hc : 0 ≤ c) (hc' : rateEnough m h K c)
    (R : Finset ℕ) :
    (∑ t ∈ R, ((m:ℝ)^n)^(t+2) * Real.exp (-((slots a K t:ℝ)*c))) ≤
      ambiguityBudget m n := by
  have l : (0:ℝ) ≤ 1/2 := by norm_num
  have u : (1/2:ℝ) < 1 := by norm_num
  have g : (∑ t ∈ R, (1/2:ℝ)^t) ≤ 2 := by
    refine ((summable_geometric_of_lt_one l u).sum_le_tsum R
      (fun _ _ => by positivity)).trans_eq ?_
    rw [tsum_geometric_of_lt_one l u]
    norm_num
  refine (Finset.sum_le_sum (s := R) (fun t _ => tests_decay hm hn na hc hc' t)).trans ?_
  rw [←Finset.mul_sum]
  apply mul_le_of_le_one_right (by unfold ambiguityBudget; positivity)
  simp only [pow_succ,←Finset.sum_mul]
  linarith only [g]

end CutOverlaps

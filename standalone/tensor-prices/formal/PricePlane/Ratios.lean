module

public import PricePlane.Routes

/-!
# Exact programming of both one-sided layer ratios

For a target cost c with |c| at most log Q, the interval of admissible
central degrees has length one. It always contains a degree strictly
between 0 and Q. Thus the two required upper bounds have *no* finite
rounding loss. A matching lower bound with loss log 4 is also uniform.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Real

/-- The integer choice is floor((Q+1)/(1+x)), capped at Q-1.
The cap is needed only at the extreme x = 1/Q. -/
theorem choose_mode (Q : ℕ) (hQ : 2 ≤ Q) (x : ℝ) (hx : 0 < x)
    (lo : 1 ≤ (Q : ℝ) * x) (hi : x ≤ Q) :
    ∃ j : ℕ, 1 ≤ j ∧ j < Q ∧
      (Q : ℝ) - j ≤ ((j : ℝ) + 1) * x ∧ (j : ℝ) * x ≤ Q - (j : ℝ) + 1 := by
  let t := ((Q : ℝ)+1)/(1+x)
  have hp : 0 < 1+x := by positivity
  have h1 : 1 ≤ t := (le_div_iff₀ hp).mpr (by linarith)
  have h2 : t ≤ Q := (div_le_iff₀ hp).mpr (by linarith)
  let j := min ⌊t⌋₊ (Q-1)
  have hj₁ : 1 ≤ j := le_min (Nat.le_floor (by simpa using h1)) (by omega)
  have hj₂ : j < Q := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hj : (j : ℝ) ≤ t :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by linarith))
  have hj' : t ≤ (j : ℝ) + 1 := by
    unfold j
    rw [Nat.cast_min,← min_add_add_right]
    apply le_min (Nat.lt_floor_add_one t).le
    rw [Nat.cast_sub (by omega : 1 ≤ Q),Nat.cast_one,sub_add_cancel]
    exact h2
  refine ⟨j,hj₁,hj₂,?_,?_⟩
  · linarith [(div_le_iff₀ hp).mp hj']
  · linarith [(le_div_iff₀ hp).mp hj]

/-- Logarithm of a quotient of adjacent binomial coefficients. -/
def rise (Q k : ℕ) : ℝ := log (Q.choose (k+1)) - log (Q.choose k)

theorem rise_ratio (Q k : ℕ) (hk : k < Q) :
    rise Q k = log ((Q : ℝ) - k) - log ((k : ℝ)+1) := by
  have ha : (0 : ℝ) < Q.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have hb : (0 : ℝ) < Q.choose (k+1) := by exact_mod_cast Nat.choose_pos hk
  have hpos : 0 < (Q : ℝ) - k := sub_pos.mpr (by exact_mod_cast hk)
  have he := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq Q k)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk.le] at he
  have hl := congrArg Real.log he
  rw [Real.log_mul hb.ne' (by positivity),Real.log_mul ha.ne' hpos.ne'] at hl
  unfold rise
  linarith

/-- Select the k+1 layer. The upper route uses k+2 and the lower uses k. -/
theorem select_layer (Q : ℕ) (hQ : 2 ≤ Q) (c : ℝ) (hc : |c| ≤ log Q) :
    ∃ k : ℕ, k+2 ≤ Q ∧ rise Q (k+1) ≤ c ∧ -rise Q k ≤ -c := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have h1 : exp c ≤ Q := by
    rw [← exp_log hq]
    exact exp_le_exp.mpr (abs_le.mp hc).2
  have h2 : exp (-c) ≤ Q := by
    rw [← exp_log hq]
    exact exp_le_exp.mpr (by linarith [(abs_le.mp hc).1])
  have hlo : 1 ≤ (Q : ℝ) * exp c := by
    rw [exp_neg,← one_div] at h2
    exact (div_le_iff₀ (exp_pos c)).mp h2
  obtain ⟨j,hj,hj',ha,hb⟩ := choose_mode Q hQ (exp c) (exp_pos c) hlo h1
  cases j with
  | zero => omega
  | succ k =>
    have hk : (k : ℝ) < Q := by exact_mod_cast (show k < Q by omega)
    have hk' : (↑(k+1 : ℕ) : ℝ) < Q := by exact_mod_cast hj'
    refine ⟨k,hj',?_,?_⟩
    · rw [rise_ratio Q _ hj',← Real.log_div (sub_pos.mpr hk').ne' (by positivity)]
      exact (log_le_iff_le_exp (div_pos (sub_pos.mpr hk') (by positivity))).mpr
        ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]))
    · rw [rise_ratio Q _ (by omega : k < Q), neg_sub,
        ← Real.log_div (by positivity) (sub_pos.mpr hk).ne']
      apply (log_le_iff_le_exp (div_pos (by positivity) (sub_pos.mpr hk))).mpr
      rw [exp_neg,← one_div,div_le_div_iff₀ (sub_pos.mpr hk) (exp_pos c)]
      push_cast at hb
      linarith

private theorem log_step {x : ℝ} (hx : 1 ≤ x) : log (x+1) - log x ≤ log 2 := by
  have hp : 0 < x := by linarith
  have he := log_le_log (show 0 < x+1 by positivity) (show x+1 ≤ 2*x by linarith)
  rw [log_mul (by norm_num) hp.ne'] at he
  linarith

theorem adjacent_gap {Q k : ℕ} (h : k+2 ≤ Q) :
    rise Q k - rise Q (k+1) ≤ log 4 := by
  rw [rise_ratio Q k (by omega), rise_ratio Q (k+1) h]
  have h1 : (k : ℝ) + 2 ≤ Q := by exact_mod_cast h
  have h2 := log_step (show 1 ≤ (Q : ℝ) - (k+1) by linarith)
  rw [show (Q : ℝ) - (k+1) + 1 = Q - (k : ℝ) by ring] at h2
  have h3 := log_step (show 1 ≤ (k : ℝ)+1 by exact le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [Nat.cast_add,Nat.cast_one,show (4 : ℝ) = 2 * 2 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  linarith

/-- Both log ratios are within log 4 of their targets. The signed
upper bounds, which suffice for interpolation, are exact. -/
theorem layer_ratios {Q : ℕ} (hQ : 2 ≤ Q) {c : ℝ} (hc : |c| ≤ log Q) :
    ∃ k : ℕ, k+2 ≤ Q ∧
      c - log 4 ≤ rise Q (k+1) ∧ rise Q (k+1) ≤ c ∧
      -c - log 4 ≤ -rise Q k ∧ -rise Q k ≤ -c := by
  obtain ⟨k,hk,hu,hd⟩ := select_layer Q hQ c hc
  have hg := adjacent_gap hk
  exact ⟨k,hk,by linarith,hu,by linarith,hd⟩

/-- The same choice at an arbitrary power, with the actual length
of the segment included in both transportation costs. -/
theorem scaled_layer {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    {l c : ℝ} (hl : 0 < l) (hc : |c| ≤ l * log d) :
    ∃ k : ℕ, k+2 ≤ d^n ∧
      n * c - l * log 4 ≤ l * rise (d^n) (k+1) ∧ l * rise (d^n) (k+1) ≤ n * c ∧
      -(n * c) - l * log 4 ≤ l * -rise (d^n) k ∧ l * -rise (d^n) k ≤ -(n * c) := by
  have hQ : 2 ≤ d ^ n := by
    refine hd.trans ?_
    simpa using Nat.pow_le_pow_right (show 0 < d by omega) (show 1 ≤ n from hn)
  have hgoal : |(n : ℝ) * c / l| ≤ log ((d^n : ℕ) : ℝ) := by
    rw [abs_div,abs_of_pos hl,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      Nat.cast_pow,log_pow,div_le_iff₀ hl]
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)).trans_eq (by ring)
  obtain ⟨k,hk,h₁,h₂,h₃,h₄⟩ := layer_ratios hQ hgoal
  have he : l * ((n : ℝ) * c / l) = n * c := mul_div_cancel₀ _ hl.ne'
  refine ⟨k,hk,?_,?_,?_,?_⟩
  · simpa only [mul_sub,he] using mul_le_mul_of_nonneg_left h₁ hl.le
  · exact (mul_le_mul_of_nonneg_left h₂ hl.le).trans_eq he
  · simpa only [mul_sub,mul_neg,he] using mul_le_mul_of_nonneg_left h₃ hl.le
  · simpa only [mul_neg,he] using mul_le_mul_of_nonneg_left h₄ hl.le

end PhasePrices.Plane

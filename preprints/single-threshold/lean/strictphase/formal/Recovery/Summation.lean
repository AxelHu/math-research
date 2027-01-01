import Recovery.Increment

/-! # Summation by parts with bounded mass errors -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Recovery
open FlagRecovery.Barrier Heights Slices
open scoped BoundedContinuousFunction

section Geometric

variable {τ : ℝ} (ht : 0 < τ)

def span (τ : ℝ) (n : ℕ) := (1 - z τ n) / (1 - exp (-τ))

lemma span_zero (τ : ℝ) : span τ 0 = 0 := by rw [span,z_zero,sub_self,zero_div]

include ht

lemma denom : 0 < 1 - exp (-τ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))

lemma below (n : ℕ) : z τ n ≤ 1 := exp_le_one_iff.mpr
  (mul_nonpos_of_nonpos_of_nonneg (by linarith : -τ ≤ 0) (Nat.cast_nonneg _))

lemma decreases (n : ℕ) : z τ (n+1) ≤ z τ n := by
  rw [z_succ]
  exact mul_le_of_le_one_right (z_pos _ _).le (sub_pos.mp (denom ht)).le

lemma span_succ (n : ℕ) : span τ (n+1) = span τ n + z τ n := by
  rw [span,span,z_succ]
  have hn := (denom ht).ne'
  field_simp
  ring

lemma span_nn (n : ℕ) : 0 ≤ span τ n :=
  div_nonneg (sub_nonneg.mpr (below ht _)) (denom ht).le

lemma span_bound (n : ℕ) : span τ n ≤ 1 / (1 - exp (-τ)) :=
  div_le_div_of_nonneg_right (sub_le_self _ (z_pos _ _).le) (denom ht).le

lemma span_limit : Tendsto (span τ) atTop (𝓝 (1 / (1-exp (-τ)))) := by
  have hh : Tendsto (z τ) atTop (𝓝 0) := by
    have he := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-τ)).le (sub_pos.mp (denom ht))
    refine he.congr' (Eventually.of_forall fun n ↦ ?_)
    rw [z,mul_comm,exp_nat_mul]
  simpa only [sub_zero] using ((tendsto_const_nhds (x := (1:ℝ))).sub hh).div_const (1-exp (-τ))

lemma discount_bounds :
    1 ≤ τ / (1-exp (-τ)) ∧ τ / (1-exp (-τ)) ≤ 1+τ := by
  rw [le_div_iff₀ (denom ht),div_le_iff₀ (denom ht)]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp τ) (exp_pos (-τ)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at he
  constructor <;> linarith only [he,add_one_le_exp (-τ)]

end Geometric

section Abel

lemma abel {P S : ℕ → ℝ} {τ C A m : ℝ} (ht : 0 < τ)
    (hs : ∀ n : ℕ, |S n - ((n:ℝ)+1) * m| ≤ C)
    (hp : ∀ n : ℕ, |(P (n+1) - P n) - z τ n * (S (n+1) - S n)| ≤ A * z (τ/2) n)
    (n : ℕ) :
    |P n - m * span τ n| ≤ |P 0| + 2*C + A * span (τ/2) n := by
  let d := fun n : ℕ ↦ S n - ((n:ℝ)+1) * m
  let r := fun n ↦ P n - m * span τ n - z τ n * d n
  have he (k : ℕ) :
      r (k+1) = r k + ((P (k+1)-P k) - z τ k * (S (k+1)-S k)) +
        (z τ k-z τ (k+1))*d (k+1) := by
    unfold r d
    rw [span_succ ht,Nat.cast_succ]
    ring
  have ht' : 0 < τ/2 := half_pos ht
  have hr (k : ℕ) :
      |r k| ≤ |P 0| + C + A * span (τ/2) k + (1 - z τ k) * C := by
    induction k with
    | zero =>
      simp only [r,span_zero,z_zero,mul_zero,sub_zero,one_mul,add_zero,sub_self,zero_mul]
      exact (abs_sub _ _).trans (add_le_add le_rfl (hs 0))
    | succ k ih =>
      rw [he,span_succ ht']
      have hu : |(z τ k-z τ (k+1))*d (k+1)| ≤ (z τ k-z τ (k+1))*C := by
        have hh := sub_nonneg.mpr (decreases ht k)
        rw [abs_mul,abs_of_nonneg hh]
        exact mul_le_mul_of_nonneg_left (hs _) hh
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
        (add_le_add ih (hp k))) hu).trans_eq ?_)
      ring
  have hu : |z τ n * d n| ≤ z τ n * C := by
    rw [abs_mul,abs_of_pos (z_pos _ _)]
    exact mul_le_mul_of_nonneg_left (hs _) (z_pos _ _).le
  rw [show P n - m * span τ n = r n + z τ n * d n from (sub_add_cancel _ _).symm]
  refine (abs_add_le _ _).trans ((add_le_add (hr n) hu).trans_eq ?_)
  ring

end Abel

section Finite

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}
variable (a : Fits ν μ K G C) (s : Second ν G D)
variable {τ : ℝ} (ht : 0 < τ) (hu : τ < 1)

def debit (C V : ℝ) := (1+C+V)+2*C

include g a s ht hu

theorem finite_bound (hf : Test K f) (n : ℕ) :
    |value ν f (power G τ (n+1)) - mean μ f * span τ n| ≤
      debit C (ν.real K) + allowance τ C D (ν.real K) * span (τ/2) n := by
  have he := abel (P := fun k ↦ value ν f (power G τ (k+1)))
    (S := fun k ↦ value ν f (level G (k+1))) (m := mean μ f) (C := C)
    (A := allowance τ C D (ν.real K)) ht (fun k ↦ by
      simpa only [Nat.cast_succ] using a.2 (k+1) (Nat.succ_pos _) f hf)
    (fun k ↦ approx g a s ht hu hf k) n
  exact he.trans (add_le_add (add_le_add (initial g a ht hu hf) le_rfl) le_rfl)

theorem bounded_integrals : ∃ L : ℝ, ∀ n : ℕ, (∫ x, power G τ (n+1) x ∂ν) ≤ L := by
  haveI := g.trace.prob
  let f : X →ᵇ ℝ := BoundedContinuousFunction.const X 1
  have hf : Test K f := by
    refine ⟨fun _ ↦ zero_le_one,(BoundedContinuousFunction.norm_const_le _).trans_eq norm_one,
      zero_le_one,fun _ _ _ _ ↦ ?_⟩
    simp [f,dist_nonneg]
  have hm : mean μ f = 1 := by simp [mean,f]
  let A := allowance τ C D (ν.real K)
  refine ⟨(1 / (1-exp (-τ))) + (debit C (ν.real K) + A * (1/(1-exp (-(τ/2))))),fun n ↦ ?_⟩
  have hh := (abs_le.mp (finite_bound g a s ht hu hf n)).2
  rw [hm,one_mul] at hh
  simp only [value,f,BoundedContinuousFunction.const_apply,one_mul] at hh
  rw [sub_le_iff_le_add,add_comm _ (span τ n)] at hh
  have hp := allowance_nn ht hu a.1 s.1 (show 0 ≤ ν.real K from measureReal_nonneg)
  exact hh.trans (add_le_add (span_bound ht n)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (span_bound (half_pos ht) n) hp)))

end Finite

end Recovery
end

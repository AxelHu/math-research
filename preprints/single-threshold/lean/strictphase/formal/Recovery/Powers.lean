import Slices.Application
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Power increments and the cost of a high density -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Recovery
open FlagRecovery.Barrier Heights Slices
open scoped BoundedContinuousFunction

section Tangent

variable {a b T τ : ℝ} (ht : 0 < τ) (hu : τ < 1)

include ht hu

lemma tangent (ha : 0 ≤ a) (hp : 0 < T) :
    a ^ (1-τ) ≤ (1-τ) * T ^ (-τ) * a + τ * T ^ (1-τ) := by
  have h := geom_mean_le_arith_mean2_weighted (sub_pos.mpr hu).le ht.le ha hp.le
    (sub_add_cancel 1 τ)
  rw [Real.rpow_neg hp.le,Real.rpow_sub hp,Real.rpow_one]
  have he : (1-τ) * (T ^ τ)⁻¹ * a + τ * (T / T ^ τ) = ((1-τ) * a + τ*T) / T^τ := by
    rw [add_div,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    ring
  rw [he,le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  exact h

lemma upper_difference (ha : 0 ≤ a) (hab : a ≤ b) (hp : 0 < T) :
    b ^ (1-τ) - a ^ (1-τ) ≤ T ^ (-τ) * (b-a) + τ * T ^ (1-τ) := by
  have he := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab)
    (sub_pos.mpr hu).le (sub_le_self _ ht.le)
  rw [add_sub_cancel] at he
  have hh := tangent ht hu (sub_nonneg.mpr hab) hp
  have hn := mul_nonneg ht.le (mul_nonneg (Real.rpow_pos_of_pos hp (-τ)).le (sub_nonneg.mpr hab))
  linarith only [he,hh,hn]

lemma lower_difference (ha : 0 ≤ a) (hab : a ≤ b) (hp : 0 < T) :
    (1-τ) * T ^ (-τ) * (b-a-b^2/T) ≤ b ^ (1-τ) - a ^ (1-τ) := by
  have hq := sub_pos.mpr hu
  have hb := ha.trans hab
  have hn : 0 ≤ (1-τ) * T ^ (-τ) := mul_nonneg hq.le (Real.rpow_pos_of_pos hp _).le
  rcases eq_or_lt_of_le hb with h|h
  · have he := le_antisymm hab (h.ge.trans ha)
    rw [he,← h]
    simp
  rcases le_total b T with hlo|hhi
  · have he := tangent ht hu ha h
    have eq : b ^ (-τ) * b = b ^ (1-τ) := by
      rw [← Real.rpow_add_one h.ne',show -τ + 1 = 1-τ by ring]
    have hi := Real.rpow_le_rpow_of_nonpos h hlo (neg_nonpos.mpr ht.le)
    calc
      _ ≤ (1-τ) * T ^ (-τ) * (b-a) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg (sq_nonneg _) hp.le)) hn
      _ ≤ (1-τ) * b ^ (-τ) * (b-a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hq.le) (sub_nonneg.mpr hab)
      _ = (1-τ) * b ^ (1-τ) - (1-τ) * b ^ (-τ) * a := by rw [mul_sub,mul_assoc,eq]
      _ ≤ _ := by linarith only [he]
  have hl : b ≤ b^2/T := (le_div_iff₀ hp).mpr (by rw [pow_two]; gcongr)
  exact (mul_nonpos_of_nonneg_of_nonpos hn (by linarith only [hl,ha])).trans
    (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hq.le))

end Tangent

section Decay

variable {τ : ℝ} (ht : 0 < τ) (hu : τ < 1)

def z (τ : ℝ) (n : ℕ) := exp (-τ * (n:ℝ))

def factor (τ : ℝ) := (1-τ) * exp (3 * τ * log τ)

def slack (τ : ℝ) := τ - 3 * τ * log τ

def threshold (τ : ℝ) (n : ℕ) := exp (n:ℝ) / τ^3

lemma z_pos (τ : ℝ) (n : ℕ) : 0 < z τ n := exp_pos _

lemma z_zero (τ : ℝ) : z τ 0 = 1 := by simp [z]

lemma z_succ (τ : ℝ) (n : ℕ) : z τ (n+1) = z τ n * exp (-τ) := by
  simp only [z,Nat.cast_succ,mul_add,mul_one,exp_add]

lemma z_base (τ : ℝ) (n : ℕ) : exp (n:ℝ) ^ (-τ) = z τ n := by
  rw [Real.rpow_def_of_pos (exp_pos _),log_exp,mul_comm,z]

include ht in
lemma threshold_pos (n : ℕ) : 0 < threshold τ n :=
  div_pos (exp_pos _) (pow_pos ht _)

include ht in
lemma scaled (n : ℕ) :
    (1-τ) * threshold τ n ^ (-τ) = factor τ * z τ n := by
  rw [Real.rpow_def_of_pos (threshold_pos ht n),threshold,log_div (exp_pos _).ne'
    (pow_pos ht _).ne',log_exp,log_pow,factor,z,mul_assoc,← exp_add]
  congr 2
  push_cast
  ring

include ht hu

omit ht in
lemma factor_pos : 0 < factor τ := mul_pos (sub_pos.mpr hu) (exp_pos _)

lemma factor_bound : factor τ ≤ 1 := by
  have hh : exp (3*τ*log τ) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (log_nonpos ht.le hu.le))
  exact (mul_le_mul_of_nonneg_left hh (sub_pos.mpr hu).le).trans
    (by rw [mul_one]; linarith)

lemma gap : 1 - factor τ ≤ slack τ := by
  have hk : 3*τ*log τ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (log_nonpos ht.le hu.le)
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (3*τ*log τ)) (sub_pos.mpr hu).le
  unfold factor slack
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos ht.le hk]

lemma slack_nn : 0 ≤ slack τ := (sub_nonneg.mpr (factor_bound ht hu)).trans (gap ht hu)

omit hu in
lemma slow (n : ℕ) : z τ n ≤ z (τ/2) n := by
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

lemma penalty (n : ℕ) :
    z τ n * τ^3 * ((n:ℝ)+3)^2 ≤ 8 * exp (3/2) * τ * z (τ/2) n := by
  let x := τ * ((n:ℝ)+3) / 2
  have ht' : 0 ≤ x := by unfold x; positivity
  have hh := pow_div_factorial_le_exp x ht' 2
  norm_num [Nat.factorial] at hh
  have hm : τ^2 * ((n:ℝ)+3)^2 ≤ 8 * exp x := by
    unfold x at *
    linarith only [hh]
  have he : z τ n * exp x ≤ exp (3/2) * z (τ/2) n := by
    unfold z x
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hu]
  calc
    _ = (τ^2 * ((n:ℝ)+3)^2) * (τ * z τ n) := by ring
    _ ≤ 8 * exp x * (τ * z τ n) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg ht.le (z_pos _ _).le)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left he ht.le]

end Decay

section TailPenalty

def big (D : ℝ) := D * exp 2 * (8 * exp (3/2))

lemma big_nn {D : ℝ} (hd : 0 ≤ D) : 0 ≤ big D := by unfold big; positivity

lemma penalty_bound {τ D : ℝ} (ht : 0 < τ) (hu : τ < 1) (hd : 0 ≤ D) (n : ℕ) :
    (factor τ * z τ n / threshold τ n) *
        (D * (((↑(n+2):ℝ)+1)^2 * exp (n+2:ℕ))) ≤
      big D * τ * z (τ/2) n := by
  have hh := penalty ht hu n
  calc
    _ = factor τ * (D * exp 2) * (z τ n * τ^3 * ((n:ℝ)+3)^2) := by
      rw [threshold,Nat.cast_add,Nat.cast_ofNat,exp_add]
      field_simp
      ring
    _ ≤ 1 * (D * exp 2) * (8 * exp (3/2) * τ * z (τ/2) n) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (factor_bound ht hu)
        (mul_nonneg hd (exp_pos _).le)) hh
        (mul_nonneg (mul_nonneg (z_pos _ _).le (by positivity)) (sq_nonneg _))
        (by positivity)
    _ = _ := by unfold big; ring

end TailPenalty

end Recovery
end

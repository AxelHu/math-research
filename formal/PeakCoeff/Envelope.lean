import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A positive envelope controls signed low-pass approximations without
assuming pointwise lower bounds for the unknown measure. -/

namespace PeakCoeff

/-- The envelope equals the current positive reading once its maximum
was attained sufficiently recently. -/
theorem persistent {p g P : ℕ → ℝ} {r ε : ℝ} {j : ℕ}
    (r1 : r < 1) (e0 : 0 ≤ ε) (gap : 4*ε ≤ 1-r)
    (read : ∀ i, P (i+1) = max (p (i+1)) (r*P i))
    (approx : ∀ i ≥ j, |p i-g i| ≤ ε*P i)
    (diff : ∀ i ≥ j, |g (i+1)-g i| ≤ ε*P i)
    (start : P j = p j) (hp : ∀ i, 0 < p i) :
    ∀ n ≥ j, P n = p n := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact start
  | succ i hi ih =>
    have h : r * P i ≤ p (i+1) := by
      by_contra! hlt
      have hm : P (i+1) = r*P i := by rw [read,max_eq_right hlt.le]
      have h0 := hp i
      have h1 := (abs_le.mp (approx i hi)).2
      have h2 := (abs_le.mp (approx (i+1) (Nat.le.step hi))).1
      have h3 := (abs_le.mp (diff i hi)).1
      rw [hm] at h2
      rw [ih] at h1 h2 h3 hlt
      have h4 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h0.le r1.le) e0
      linarith only [h1,h2,h3,h4,hlt,mul_le_mul_of_nonneg_right gap h0.le,
        mul_nonneg e0 h0.le]
    rw [read,max_eq_left h]

theorem peak_or_initial {p g P : ℕ → ℝ} {r ε : ℝ} {j : ℕ}
    (r1 : r < 1) (e0 : 0 ≤ ε) (gap : 4*ε ≤ 1-r)
    (read : ∀ i, P (i+1) = max (p (i+1)) (r*P i))
    (approx : ∀ i ≥ j, |p i-g i| ≤ ε*P i)
    (diff : ∀ i ≥ j, |g (i+1)-g i| ≤ ε*P i)
    (hp : ∀ i, 0 < p i) (n : ℕ) :
    P (j+n) = p (j+n) ∨ P (j+n) = r^n * P j := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rcases ih with ha|ha
    · exact Or.inl (persistent r1 e0 gap read
        (j := j+n) (fun i hi => approx i (le_trans (Nat.le_add_right j n) hi))
        (fun i hi => diff i (le_trans (Nat.le_add_right j n) hi)) ha hp _
        (Nat.le_succ _))
    · rw [← Nat.add_assoc,read,ha,pow_succ']
      rcases le_total (p (j+n+1)) (r*(r^n * P j)) with he|he
      · right
        rw [max_eq_right he,mul_assoc]
      · left
        exact max_eq_left he

theorem max_growth {g e a : ℕ → ℝ} {r t ε : ℝ}
    (ht : 0 ≤ t) (he : 0 ≤ ε)
    (hg : ∀ n, |g (n+1)-a n*g n| ≤ ε*(|g n|+e n))
    (hn : ∀ n, e (n+1) = r*e n)
    (h0 : e 0 ≤ g 0) (hp : ∀ i, 0 ≤ e i) (ha : ∀ n, r+2*ε ≤ a n)
    (hb : ∀ n, t+2*ε ≤ a n) (n : ℕ) :
    e n ≤ g n ∧ t^n * g 0 ≤ g n := by
  induction n with
  | zero => exact ⟨h0,by simp⟩
  | succ n ih =>
    have hc := (hp n).trans ih.1
    have hh := (abs_le.mp (hg n)).1
    rw [abs_of_nonneg hc] at hh
    have hm := mul_le_mul_of_nonneg_left ih.1 he
    constructor
    · rw [hn]
      have hr : 0 ≤ r ∨ e n = 0 := by
        by_cases h : e n = 0
        · exact Or.inr h
        have hn0 := hp (n+1)
        rw [hn] at hn0
        exact Or.inl (nonneg_of_mul_nonneg_left hn0 (lt_of_le_of_ne (hp n) (Ne.symm h)))
      rcases hr with hx|hx
      · linarith only [hh,hm,mul_le_mul_of_nonneg_left ih.1 hx,
          mul_le_mul_of_nonneg_right (ha n) hc]
      · rw [hx,mul_zero]
        linarith only [hh,hm,mul_le_mul_of_nonneg_right (hb n) hc,mul_nonneg ht hc]
    · rw [pow_succ',mul_assoc]
      linarith only [hh,hm,mul_le_mul_of_nonneg_right (hb n) hc,
        mul_le_mul_of_nonneg_left ih.2 ht]

end PeakCoeff

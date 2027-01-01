import PNLevelCover

/-! # Arbitrarily small exponential growth for a product superlevel cover -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open Filter
open scoped Topology

namespace Noise
variable {b : ℕ} (D : Noise b)

theorem thin {r : ℝ} (hr : 1 < r) :
    ∃ p : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ D.growth p ≤ r * t^(2*p) := by
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one
    (show 0 < (r-1)/(2*b+2) by exact div_pos (by linarith) (by positivity)) D.q1
  have h : D.growth p < r := by
    have u := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*b+2)).mp hp
    unfold growth
    linarith
  have op : IsOpen {x : ℝ | D.growth p < r*x^(2*p)} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_id.pow _))
  have near : ∀ᶠ t in 𝓝 (1:ℝ), 0 < t ∧ D.growth p < r*t^(2*p) :=
    (lt_mem_nhds zero_lt_one).and (op.mem_nhds (by simpa using h))
  obtain ⟨t,ht,ht0,bound⟩ := ((frequently_lt_nhds (1:ℝ)).and_eventually near).exists
  exact ⟨p,t,ht0,ht,bound.le⟩

theorem exponential_cover (hb : 1 < b) {r : ℝ} (hr : 1 < r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ n : ℕ, ∃ s : Finset ℤ,
      s.card ≤ 2 * r^n ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → t^n ≤ D.test (n+1) x →
        ∃ z ∈ s, |(b:ℝ)^n*x-z| ≤ 1/2 := by
  obtain ⟨p,t,ht,ht',cost⟩ := D.thin hr
  refine ⟨t,ht,ht',fun n => ?_⟩
  obtain ⟨s,bound,cover⟩ := D.level_cover hb p n (pow_pos ht n)
  refine ⟨s,?_,cover⟩
  have hg : 0 ≤ D.growth p :=
    add_nonneg zero_le_one (mul_nonneg (by positivity) (pow_nonneg D.q0 _))
  apply le_of_mul_le_mul_right _ (show 0 < (t^n)^(2*p) by positivity)
  refine bound.trans ?_
  have h := pow_le_pow_left₀ hg cost n
  rw [mul_pow, ← pow_mul, Nat.mul_comm (2*p) n, pow_mul] at h
  rw [mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left h zero_le_two

end Noise

end Normality

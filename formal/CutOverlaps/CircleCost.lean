import CutOverlaps.CircleGeometry

/-! On the chosen circle the ratio of any two evaluations
of one coefficient is bounded by an exponential with
polynomial logarithm. -/

noncomputable section
open Metric Finset Polynomial
namespace CutOverlaps.Barrier

def price (n : ℕ) := (1+3*margin n)*n

def jump (n : ℕ) := 2*(price n + n)+1

def loss (n : ℕ) := jump n*(n*n+1)

variable {z w a c : ℂ} {r R : ℝ} {n : ℕ} {P : ℕ → ℂ[X]}

theorem price_bound (n : ℕ) :
    (1+3*(margin n : ℝ))^n ≤ (2:ℝ)^(price n) := by
  rw [price,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (1+3*margin n).lt_two_pow_self.le

theorem jump_bound (n : ℕ) : (2^(price n)*(n:ℝ))^2 < 2^(jump n) := by
  have less : (n:ℝ) < 2^n := by exact_mod_cast n.lt_two_pow_self
  rw [jump,pow_succ (2:ℝ) (2*(price n+n)),mul_comm 2 (price n + n),pow_mul,pow_add (2:ℝ) (price n) n]
  have step : (2^(price n)*(n:ℝ))^2 ≤ (2^price n*2^n)^2 := by gcongr
  exact step.trans_lt (by linarith only [show (0:ℝ) < (2^price n*2^n)^2 by positivity])

theorem coefficients (pos : 0 < r) (short : R ≤ 3*r/2)
    (size : ∀ i ∈ range n, (P i).natDegree ≤ n) (live : ∃ i ∈ range n, P i ≠ 0)
    (away : ∀ z ∈ sphere a R, ∀ w ∈ roots P n, r/(margin n : ℝ) ≤ dist z w) :
    Coefficients P n (sphere a R) (2^price n) := by
  have pm := margin_pos n
  constructor
  · intro x hx
    obtain ⟨i,hi,ne⟩ := live
    refine ⟨i,hi,fun bad => ?_⟩
    have far := away x hx x (member hi ((mem_roots ne).mpr bad))
    rw [dist_self] at far
    exact (div_pos pos pm).not_ge far
  intro z hz w hw i hi
  refine le_trans (ratio _ (size i hi) (show 1 ≤ 1+3*(margin n : ℝ) by linarith) ?_)
    (mul_le_mul_of_nonneg_right (price_bound n) (norm_nonneg _))
  intro x root
  have far := (div_le_iff₀ pm).mp (away w hw x (member hi root))
  have close := dist_triangle_right z w a
  rw [mem_sphere.mp hz,mem_sphere.mp hw] at close
  linarith only [far,close,short,dist_triangle z w x]

end CutOverlaps.Barrier

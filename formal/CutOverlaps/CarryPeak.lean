import CutOverlaps.AnnularBound

/-! Move a near-peak by one bounded step. A cost n (at least one)
in the base-two logarithm becomes at most 4n. -/

noncomputable section
open Set Metric
namespace CutOverlaps.Zeros

variable {f : ℂ → ℂ} {c z w : ℂ} {r M : ℝ} {n : ℕ}

theorem middle_decay (pos : 0 < r)
    (diff : DifferentiableOn ℂ f (closedBall c (4*r)))
    (outer : ∀ y ∈ closedBall c (4*r), ‖f y‖ ≤ M)
    (inner : ∀ y ∈ closedBall c r, (4:ℝ)^n * ‖f y‖ ≤ M)
    (hz : z ∈ closedBall c (2*r)) :
    (2:ℝ)^n * ‖f z‖ ≤ M := by
  by_cases near : z ∈ closedBall c r
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (2:ℝ) ≤ 4) n) (norm_nonneg _)).trans (inner z near)
  have out : r < dist z c := lt_of_not_ge (mt mem_closedBall.mpr near)
  have mid : z ∈ ringRegion c r :=
    ⟨out,(mem_closedBall.mp hz).trans_lt (by linarith only [pos])⟩
  have q := annular_quotient pos diff outer inner mid
  have atMost : 2*dist z c ≤ 4*r := by linarith only [mem_closedBall.mp hz]
  have nz := pos.trans out
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at q
  apply (mul_le_mul_iff_left₀ (pow_pos nz n)).mp
  calc
    _ = ‖f z‖ * (2*dist z c)^n := by rw [mul_pow]; ring
    _ ≤ ‖f z‖ * (4*r)^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) atMost n) (norm_nonneg _)
    _ ≤ _ := q

def Peak (f : ℂ → ℂ) (M r : ℝ) (c : ℂ) (n : ℕ) :=
  ∃ w ∈ closedBall c r, M ≤ (2:ℝ)^n * ‖f w‖

theorem Peak.more {m : ℕ} (h : Peak f M r c n) (grow : n ≤ m) :
    Peak f M r c m := by
  obtain ⟨w,hw,e⟩ := h
  exact ⟨w,hw,e.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) grow) (norm_nonneg _))⟩

theorem carry (pos : 0 < r) (nz : 0 < M)
    (diff : DifferentiableOn ℂ f (closedBall c (4*r)))
    (outer : ∀ y ∈ closedBall c (4*r), ‖f y‖ ≤ M)
    (small : dist w c ≤ r) (nonzero : 0 < n) (h : Peak f M r w n) :
    Peak f M r c (4*n) := by
  obtain ⟨z,hz,low⟩ := h
  have mid : z ∈ closedBall c (2*r) := mem_closedBall.mpr
    ((dist_triangle z w c).trans (by linarith only [mem_closedBall.mp hz,small]))
  have peak : Peak f M r c (2*(n+1)) := by
    by_contra miss
    have upper (y) (hy : y ∈ closedBall c r) : (4:ℝ)^(n+1)*‖f y‖ ≤ M := by
      rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul]
      exact le_of_not_gt (fun gt => miss ⟨y,hy,gt.le⟩)
    have limit := middle_decay pos diff outer upper mid
    rw [pow_succ] at limit
    linarith only [low,limit,nz]
  exact peak.more (by omega)

end CutOverlaps.Zeros

import CutOverlaps.SegmentNorm

/-! Keep the multiplicities in the local division argument.
A monic polynomial of degree at most the binary growth budget
records the loss at every point of the smaller disk. -/

noncomputable section
open Set Metric Polynomial
namespace CutOverlaps.Segment
open Zeros

variable {f g : ℂ → ℂ} {c w : ℂ} {r : ℝ} {n : ℕ}

def Shield (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (n : ℕ) :=
  ∃ p : ℂ[X], p.Monic ∧ p.natDegree ≤ n ∧
    ∀ z ∈ closedBall c (2*r),
      ‖p.eval z‖ * ‖f c‖ ≤ (2:ℝ)^(2*(n+1)) * ‖f z‖

theorem constant (pos : 0 < r)
    (diff : DifferentiableOn ℂ f (closedBall c (32*r)))
    (growth : ∀ y ∈ closedBall c (32*r), ‖f y‖ ≤ (2:ℝ)^n * ‖f c‖)
    (live : ∀ y ∈ ball c (8*r), f y ≠ 0) : Shield f c r n := by
  have sub : ball c (8*r) ⊆ closedBall c (32*r) := by
    intro y hy
    exact mem_closedBall.mpr ((mem_ball.mp hy).le.trans (by linarith only [pos]))
  refine ⟨1,monic_one,by simp,?_⟩
  intro z hz
  rw [eval_one,norm_one,one_mul]
  exact (zero_free pos (diff.mono sub) live (fun _ h => growth _ (sub h)) hz).1

theorem Shield.insert (h : Shield g c r n) (small : 8*r ≤ 1)
    (near : w ∈ ball c (8*r)) (eq : f = fun z => (z-w)*g z) :
    Shield f c r (n+1) := by
  obtain ⟨p,monic,size,test⟩ := h
  refine ⟨(X-C w)*p,(monic_X_sub_C w).mul monic,?_,?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]
    omega
  intro z hz
  have cmp : ‖f c‖ ≤ ‖g c‖ := by
    rw [factored_norm eq c]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((dist_comm c w).le.trans ((mem_ball.mp near).le.trans small))
  rw [eval_mul,eval_sub,eval_X,eval_C,norm_mul,←dist_eq_norm,factored_norm eq z]
  have up : (2:ℝ)^(2*(n+1)) ≤ (2:ℝ)^(2*(n+1+1)) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ = dist z w * (‖p.eval z‖ * ‖f c‖) := mul_assoc _ _ _
    _ ≤ dist z w * ((2:ℝ)^(2*(n+1)) * ‖g z‖) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left cmp (norm_nonneg _)).trans
        (test z hz)) dist_nonneg
    _ = (2:ℝ)^(2*(n+1)) * (dist z w * ‖g z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right up (by positivity)

theorem shield (pos : 0 < r) (small : 8*r ≤ 1)
    (diff : DifferentiableOn ℂ f (closedBall c (32*r))) (nz : f c ≠ 0)
    (growth : ∀ y ∈ closedBall c (32*r), ‖f y‖ ≤ (2:ℝ)^n * ‖f c‖) :
    Shield f c r n := by
  induction n generalizing f with
  | zero =>
    refine constant pos diff growth ?_
    intro y hy hyz
    obtain ⟨g,eq,_,bound⟩ := peel pos (by positivity) diff growth hy hyz
    have live : g c ≠ 0 := by
      intro zero
      exact nz (by simp only [eq,zero,mul_zero])
    have low := norm_pos_iff.mpr live
    have high := bound c (mem_closedBall_self (by positivity))
    rw [pow_zero,one_mul] at high
    linarith only [high,low]
  | succ n prev =>
    by_cases live : ∀ y ∈ ball c (8*r), f y ≠ 0
    · exact constant pos diff growth live
    push Not at live
    obtain ⟨w,hw,zero⟩ := live
    obtain ⟨g,eq,dg,bound⟩ := peel pos (by positivity) diff growth hw zero
    have g0 : g c ≠ 0 := by
      intro vanishes
      exact nz (by simp only [eq,vanishes,mul_zero])
    have lower (y) (hy : y ∈ closedBall c (32*r)) :
        ‖g y‖ ≤ (2:ℝ)^n * ‖g c‖ := by
      have q := bound y hy
      rw [pow_succ] at q
      linarith only [q,norm_nonneg (g y)]
    exact (prev dg g0 lower).insert small hw eq

end CutOverlaps.Segment

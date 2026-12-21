import CutOverlaps.ZeroFree
import CutOverlaps.PeelZero

/-! Bounds outside disks centered at the removed zeros. The
centers do not depend on the eventual exclusion radius. -/

noncomputable section
open Set Metric Filter Topology
open scoped Classical
namespace CutOverlaps.Zeros

variable {f g : ℂ → ℂ} {c w : ℂ} {r : ℝ} {n : ℕ} {S : Finset ℂ}

def Protected (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (n : ℕ) (S : Finset ℂ) :=
  ∀ z ∈ closedBall c (2*r), ∀ t ∈ Ioc (0:ℝ) r, (∀ w ∈ S, t < dist z w) →
    f z ≠ 0 ∧
    ‖f c‖ * t^n ≤ (2:ℝ)^(2*(n+1)) * ‖f z‖ ∧
    t * ‖deriv f z / f z‖ ≤ 4*((n+1:ℕ):ℝ)

theorem free_protected (pos : 0 < r) (small : 8*r ≤ 1)
    (diff : DifferentiableOn ℂ f (closedBall c (32*r)))
    (growth : ∀ y ∈ closedBall c (32*r), ‖f y‖ ≤ (2:ℝ)^n * ‖f c‖)
    (live : ∀ y ∈ ball c (8*r), f y ≠ 0) : Protected f c r n ∅ := by
  have sub : ball c (8*r) ⊆ closedBall c (32*r) := by
    intro y hy
    exact mem_closedBall.mpr ((mem_ball.mp hy).le.trans (by linarith only [pos]))
  intro z hz t ht _
  obtain ⟨a,b⟩ := zero_free pos (diff.mono sub) live (fun _ h => growth _ (sub h)) hz
  have near := (mem_closedBall.mp hz).trans_lt (by linarith only [pos] : 2*r < 8*r)
  have h1 : t ≤ 1 := ht.2.trans (by linarith only [pos,small])
  refine ⟨live _ (mem_ball.mpr near),(mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ ht.1.le h1)).trans a,?_⟩
  rw [le_div_iff₀ pos] at b
  exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans ((mul_comm _ _).le.trans b)

theorem Protected.restore (pos : 0 < r) (small : 8*r ≤ 1) (hw : w ∈ ball c (8*r))
    (eq : f = fun z => (z-w)*g z)
    (diff : DifferentiableOn ℂ g (closedBall c (32*r)))
    (h : Protected g c r n S) :
    Protected f c r (n+1) (insert w S) := by
  intro z hz t ht far
  have away := far w (Finset.mem_insert_self _ _)
  obtain ⟨live,cost,slope⟩ := h z hz t ht (fun y hy => far y (Finset.mem_insert_of_mem hy))
  have nz := dist_pos.mp (ht.1.trans away)
  have smooth : DifferentiableAt ℂ g z :=
    diff.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds
      (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt
        (show 2*r < 32*r by linarith only [pos])))) ball_subset_closedBall)
  refine ⟨?_,?_,?_⟩
  · rw [eq]
    exact mul_ne_zero (sub_ne_zero.mpr nz) live
  · have cmp : ‖f c‖ ≤ ‖g c‖ := by
      rw [factored_norm eq c]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((dist_comm c w).le.trans ((mem_ball.mp hw).le.trans small))
    have pow : (2:ℝ)^(2*(n+1)) ≤ (2:ℝ)^(2*(n+1+1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have nz' := ht.1
    rw [pow_succ t,←mul_assoc,factored_norm eq z]
    calc
      _ ≤ (2:ℝ)^(2*(n+1)) * ‖g z‖ * t := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right cmp (pow_nonneg nz'.le _)).trans cost) nz'.le
      _ = (2:ℝ)^(2*(n+1)) * (t * ‖g z‖) := by ring
      _ ≤ _ := mul_le_mul pow (mul_le_mul_of_nonneg_right away.le (norm_nonneg _))
        (by positivity) (by positivity)
  · rw [factored_log eq smooth live nz]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.1.le).trans ?_
    rw [mul_add,norm_inv,←dist_eq_norm,←div_eq_mul_inv]
    have low := (div_le_one (ht.1.trans away)).mpr away.le
    push_cast at slope ⊢
    linarith only [low,slope]

end CutOverlaps.Zeros

import FibreEntropy.Polynomials

/-!
# Bounded real solutions on recorded triangles

Equality of carries imposes the heat identity. Unlike the single-point
escape estimate in #258, no smallness of a circle representative is needed.
-/

open TwoStrips Real Polynomial
open scoped Polynomial

namespace FibreEntropy
noncomputable section

variable {a n i j : ℕ} {U V : ℤ} {x : ℝ} {Y : GridValues} {g : ℤ[X]}

/-- A real solution bounded on the sites of a record. -/
def Sound (a : ℕ) (Y : GridValues) (i j : ℕ) : Prop :=
  Heat a Y i j ∧ |Y i j| ≤ 2

theorem filter_heat (hs : InTriangle (Sound a Y) i j (2*n)) :
    Heat a (filtered a Y n) i j := by
  induction n generalizing i j with
  | zero => exact hs.base.1
  | succ n ih =>
    have h₁ := ih (hs.shift 1 0 (2*n) (by omega))
    have h₂ := ih (hs.shift 2 0 (2*n) (by omega))
    simp only [Heat, filtered, Nat.add_zero] at h₁ h₂ ⊢
    split
    · linarith
    · exact h₁

theorem filter_decay (ha : 2 ≤ a) (hs : InTriangle (Sound a Y) i j (2*n)) :
    |filtered a Y n i j| ≤ 2 * exp (-scale a / 3)^n := by
  induction n generalizing i j with
  | zero => simpa only [filtered, pow_zero, mul_one] using hs.base.2
  | succ n ih =>
    have h₀ := ih (hs.shift 0 0 (2*n) (by omega))
    have h₁ := ih (hs.shift 0 1 (2*n) (by omega))
    have h₂ := ih (hs.shift 0 2 (2*n) (by omega))
    have he := filter_heat (hs.shift 0 0 (2*n) (by omega))
    have he₁ := filter_heat (hs.shift 1 0 (2*n) (by omega))
    have he₂ := filter_heat (hs.shift 0 1 (2*n) (by omega))
    rw [filtered, pow_succ, ← mul_assoc]
    split
    next h =>
      subst a
      have hc := congrArg abs (critical_step he he₁ he₂)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hc
      have hb := le_trans (abs_sub _ _) (add_le_add h₀ h₂)
      have hlo := mul_le_mul_of_nonneg_left critical_ratio
        (by positivity : 0 ≤ 2 * exp (-scale 2 / 3)^n)
      simp only [Nat.add_zero] at hc hb ⊢
      linarith
    next h =>
      have h3 : 3 ≤ a := by omega
      have hc := congrArg abs he
      rw [abs_mul, Nat.abs_cast] at hc
      have hb := le_trans (abs_add_le _ _) (add_le_add h₀ h₁)
      apply le_trans _ (mul_le_mul_of_nonneg_left (ordinary_ratio h3) (by positivity))
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      simp only [Nat.add_zero] at hc hb ⊢
      linarith

def project (g : ℤ[X]) (Z : GridValues) : GridValues :=
  fun i j => ∑ u ∈ Finset.range (g.natDegree+1), Z (i+u) j * (g.coeff u : ℝ)

theorem project_lifts (hl : Lifts U V x Y) (g : ℤ[X]) :
    Lifts U V (((g.eval U : ℤ) : ℝ)*x) (project g Y) := by
  intro i j
  have h : Represents U ((V : ℝ)^j*x) (fun t => Y t j) := by
    intro t
    rw [← mul_assoc]
    exact hl t j
  have hres := h.residue (p := g) le_rfl i
  unfold project
  simpa only [mul_assoc, mul_left_comm] using hres

theorem project_heat (hs : InTriangle (Sound a Y) i j (2*n+g.natDegree)) :
    Heat a (project g (filtered a Y n)) i j := by
  unfold Heat project
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_range] at hu
  have he := filter_heat (hs.shift u 0 (2*n) (by omega))
  simp only [Heat, Nat.add_zero] at he
  rw [Nat.add_right_comm i 1 u, ← mul_assoc, he, add_mul]

theorem project_bound (ha : 2 ≤ a) (hg : g ≠ 0)
    (hs : InTriangle (Sound a Y) i j (2*n+g.natDegree)) :
    |project g (filtered a Y n) i j| ≤
      2 * exp (-scale a / 3)^n * exp (2*weight a g) := by
  have h := mul_le_mul_of_nonneg_left (basic_height ha hg)
    (by positivity : 0 ≤ 2 * exp (-scale a / 3)^n)
  refine le_trans ?_ h
  unfold project coeffMass
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro u hu
  rw [Finset.mem_range] at hu
  rw [abs_mul, Int.cast_one, one_mul]
  exact mul_le_mul_of_nonneg_right (filter_decay ha (hs.shift u 0 (2*n) (by omega)))
    (abs_nonneg _)

theorem project_small {W w : ℝ} (ha : 2 ≤ a) (hg : g ≠ 0)
    (hw : 1/2 ≤ w) (hW : W = w + weight a g)
    (hn : n = iterations (scale a) W)
    (hs : InTriangle (Sound a Y) i j (2*n+g.natDegree)) :
    |project g (filtered a Y n) i j| ≤ exp (-6*w) := by
  have hA : 0 < scale a := by linarith [scale_ge_one ha]
  have hw₁ := cost_nonneg ha hg
  have hn' : 100*W ≤ (n : ℝ)*scale a := by
    rw [hn]
    exact (div_le_iff₀ hA).mp (Nat.le_ceil _)
  refine (project_bound ha hg hs).trans ?_
  have ht := mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le
    (by positivity : 0 ≤ exp (-scale a / 3)^n)
  refine (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

end
end FibreEntropy

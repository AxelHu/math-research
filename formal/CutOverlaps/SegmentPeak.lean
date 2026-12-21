import CutOverlaps.ZeroPolynomial

/-! Transfer a binary near-maximum to a real segment at
a cost linear in its rank. The segment is independent of the
function. Repeated zeros incur no logarithmic loss. -/

noncomputable section
open Set Metric Filter Topology
namespace CutOverlaps.Segment
open Zeros

variable {f : ℂ → ℂ} {c : ℂ} {u δ M r : ℝ} {n L : ℕ}

theorem to_dyadic (x : ℝ) : ∃ b : ℕ, x ≤ (2:ℝ)^b :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop x)).exists

theorem polynomial_price (positive : 0 < n) {d : ℕ} (le : d ≤ n)
    (pos : 0 < δ) (small : δ ≤ 1) (price : cost δ ≤ (2:ℝ)^L)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (high : M ≤ (2:ℝ)^n * x) (diff : 1 ≤ cost δ ^ (d+1) * y)
    (low : y*x ≤ (2:ℝ)^(2*(n+1)) * z) :
    M ≤ (2:ℝ)^((2*L+5)*n) * z := by
  have exp : cost δ ^ (d+1) ≤ (2:ℝ)^(L*(n+1)) := by
    rw [pow_mul]
    exact (pow_le_pow_right₀ (cost_ge pos small) (Nat.succ_le_succ le)).trans
      (pow_le_pow_left₀ (zero_le_one.trans (cost_ge pos small)) price _)
  have cmp : 1 ≤ (2:ℝ)^(L*(n+1)) * y :=
    diff.trans (mul_le_mul_of_nonneg_right exp hy)
  calc
    M ≤ (2:ℝ)^n * x := high
    _ ≤ (2:ℝ)^n * (((2:ℝ)^(L*(n+1)) * y) * x) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx cmp) (by positivity)
    _ ≤ (2:ℝ)^n * ((2:ℝ)^(L*(n+1)) * ((2:ℝ)^(2*(n+1)) * z)) := by
      rw [mul_assoc ((2:ℝ)^(L*(n+1))) y x]
      gcongr
    _ = (2:ℝ)^(n+L*(n+1)+2*(n+1)) * z := by rw [pow_add,pow_add]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hz
      nlinarith [Nat.mul_le_mul_left L (show 1 ≤ n from positive)]

theorem real_peak {J : Set ℂ} (pos : 0 < r) (small : 8*r ≤ 1)
    (room : closedBall (u:ℂ) (33*r) ⊆ J) (bounds : Bounded J f M)
    (positive : 0 < n) (peak : Peak f M r (u:ℂ) n)
    (segment : δ ∈ Ioc (0:ℝ) r) (price : cost δ ≤ (2:ℝ)^L) :
    ∃ t ∈ Icc u (u+δ), M ≤ (2:ℝ)^((2*L+5)*n) * ‖f t‖ := by
  obtain ⟨c,hc,rank⟩ := peak
  have sub : closedBall c (32*r) ⊆ J := by
    intro z hz
    apply room
    exact mem_closedBall.mpr ((dist_triangle _ c _).trans
      (by linarith only [mem_closedBall.mp hz,mem_closedBall.mp hc]))
  have live : f c ≠ 0 := by
    intro zero
    rw [zero,norm_zero,mul_zero] at rank
    exact bounds.pos.not_ge rank
  obtain ⟨p,monic,size,test⟩ := shield pos small (bounds.smooth.mono sub) live
    (fun y hy => (bounds.bound y (sub hy)).trans rank)
  have upper := segment.2.trans (by linarith only [pos,small] : r ≤ 1)
  obtain ⟨t,ht,lower⟩ := sample monic u segment.1 upper
  have near : (t:ℂ) ∈ closedBall c (2*r) := by
    apply mem_closedBall.mpr
    refine (dist_triangle _ (u:ℂ) _).trans ?_
    rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2,segment.2,mem_closedBall.mp hc,dist_comm (u:ℂ) c]
  exact ⟨t,ht,polynomial_price positive size segment.1 upper price
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) rank lower (test _ near)⟩

end CutOverlaps.Segment
